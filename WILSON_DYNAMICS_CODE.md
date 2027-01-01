# An exact discrete observation of a Wilson crossing

31 December 2026 · Proof for review · [Earlier sign experiment](WILSON_ONE_STEP_SIGN_RECORD.md) · [Wilson masks](WILSON_DYNAMICS_MASK.md) · [Tree order](WILSON_DYNAMICS_STRIPS.md#2-ordering-the-cut-and-disposing-of-the-winding-data) · [Checks](scripts/check_wilson_dynamics.py)

## 1. Two recorded crossings

Take the ordinary periodic four-dimensional $SU(2)$ Wilson law, temporal size $N=2m\ge6$ ticks, spatial side $n\ge6$, $S=n^3$, half-trace coefficient $b>0$ and all sectors. Write $Z=\operatorname{Tr}Q^N$ in Perron units. We give a countable randomized record of a crossing. Its prefix code satisfies
$$
       \Pr\{L_{\rm bits}>C(S+\log(1+b)+v)\}\le C e^{-c(S+v)}
                             \quad(v\ge0).                          \tag{1}
$$
The encoder reads both spatial arrays and the intervening time links. The earlier experiment restricted to independent coordinate queries has different inputs.

Let $p$ be the table of two opposite records, and $q$ any product law. Choose independent uniform spatial origins for the encoders and include them in the output. Translations then act on the labels by permutations. For $n$ even let $p_H$ translate the second record by the spatial half-shift $H$, and put $\chi=\operatorname{Tr}(V_H Q^N)/Z$. For affinity $\mathcal A(p,q)=\sum\sqrt{pq}$ we obtain
$$
         \mathcal A(p,q)\le Z^{-1/2},\qquad
                           \mathcal A(p,p_H)\le\chi.                 \tag{2}
$$
In particular $\log Z\le I_p$, the mutual information, by taking the product of marginals and applying Jensen. Also $1-\chi\le 1-\mathcal A(p,p_H)$ in the direction needed in [the one-shift proof](WILSON_ONE_SHIFT.md#1-result-and-quantifiers).

## 2. Exact separation by nested boxes

Use coordinates relative to the chosen origin. Transform the old array and the new array transported into its frame by the based vertex gauge setting the old [tree](WILSON_DYNAMICS_STRIPS.md#2-ordering-the-cut-and-disposing-of-the-winding-data) to identity. Write $x,y$ for the transformed arrays. Up to constants each temporal weight is $K(x_e,y_e)=e^{-b|x_e-y_e|^2/2}$. Tree factors $K(1,y_e)$ stay entirely on the new side.

On each remaining edge use nested ambient half-open boxes in $\mathbb R^4$ of side $d_j=2^{-j}/B$, $B=\lceil\sqrt{1+b}\rceil$, with boundaries at integer multiples of $d_j$. Write $K_C(y)=\inf_{v\in C}e^{-b|v-y|^2/2}$, computable from the corners. For a level-zero box set its parent value to zero. We have the nonnegative expansion
$$
  K(x,y)=\sum_{j\ge0}\sum_{C\text{ at level }j}
           \mathbf1_C(x)[K_C(y)-K_{\mathrm{parent}(C)}(y)] .         \tag{3}
$$
For each $x$ the series telescopes. Independently at each edge given the crossing, draw $(j,C)$ with probabilities given by the terms divided by $K(x,y)$.

For each label $a$ the recorded insertion after temporal link integration is a rank-one kernel $M_a=u_a\otimes v_a$ with nonnegative factors and $\sum_a M_a=Q$. The box indicators refer only to the old field. At fixed old field the based gauge can be absorbed into the Haar integration variables on the time links, so the new-side factor is independent of the old field after integration. This is a change of variables in the weighted integral. Split the spatial half weights, origin probability and normalization between the two factors equivariantly.

## 3. Size

For $C_r(x)$ the level-$r$ box, its diameter $2d_r$ gives
$$
 \Pr(j>r\mid x,y)=1-K_{C_r(x)}(y)/K(x,y)
       \le 2bd_r|x-y|+2bd_r^2\le C2^{-r}(1+\sqrt{bS_{\rm time}}),   \tag{4}
$$
with $S_{\rm time}=|x-y|^2/2$. For $0<\theta<\log2$ the conditional expectation of $e^{\theta j}$ is at most $C_\theta(1+\sqrt{bS_{\rm time}})\le C'_\theta e^{bS_{\rm time}/4}$. By conditional independence and the [common-direction plaquette estimate](WILSON_FACE_LAPLACE_ORDER.md#1-bound), the sum of levels has exponential moment at most $\exp(C S)$. Unary $j$ and four bits per refinement cost $1+5j$ bits.

Send the three closing links through the origin at level zero for $O(1+\log B)$ bits each. Each subsequent coarse box completes a spatial square in the tree order. Fix one unit representative in the closure of each occupied coarse box. The three earlier representatives predict the fourth link up to chord distance $\sqrt{2S_{\rm space}}+6/B$ by invariance under multiplication and inversion. Send each signed coordinate index relative to the predicted index. Its modulus is at most $7+B\sqrt{2S_{\rm space}}$. A sign and unary magnitude suffice. Each used square has just one last edge.

Thus the total coarse cost including the origin is bounded by $C(S+\log(1+b)+\sum_f b S_f)$ over distinct spatial squares. The [arbitrary-face estimate](WILSON_FACE_LAPLACE_ORDER.md#1-bound) bounds the exponential moment of that price sum at coefficient $1/4$ by $\exp(C S)$. Apply exponential Markov separately to the two costs to get (1). The decoder knows the edge order and number of positions, with fixed lengths or unary delimiters at each field.

## 4. Exchange and truncation

Put $C_{ab}=\langle v_a,Q^{m-1}u_b\rangle$. Composition gives $Zp_{ab}=C_{ab}C_{ba}$. Let $B_{ab}=\sqrt{p_{ab}}$. This symmetric matrix has Hilbert–Schmidt norm one. For each integer $k\ge1$, multiply around a cycle of length $2k$ and apply Cauchy–Schwarz between the two orientations. Both unrestricted sums before taking their geometric mean give the same trace, so
$$
              \operatorname{Tr}B^{2k}\le
                      \operatorname{Tr}Q^{kN}/Z^k.
$$
These manipulations follow first on finite label sets, then by nonnegative summation or Hilbert–Schmidt approximation. Taking $2k$-th roots and using $1\le\operatorname{Tr}Q^{kN}\le Z$ gives $\|B\|\le Z^{-1/2}$. Test on the two unit marginal square roots of a product law. For the shift use $C_{Hb,a}=C_{b,Ha}$. Cauchy–Schwarz pairs the two sums of $C_{ab}C_{b,Ha}$ and $C_{a,Hb}C_{ba}$. Each is $\operatorname{Tr}(V_H Q^N)$ by the equivariant factorization, proving (2).

Truncate a record exceeding the threshold in (1) to an exceptional symbol. Test for excessive length by a translation-invariant rule, using a fixed bit length for the origin. With probability at most $\epsilon=2C e^{-c(S+v)}$ some record is exceptional, for either of the two laws in the shift comparison. Off this set the tables have their exact entries. Cauchy–Schwarz on the exceptional entries costs at most $\sqrt\epsilon$ in the product comparison and $\epsilon$ in the shift comparison. The ordinary coding bound alone is too large to imply the required correlations are small.

## 5. A thermal tail from two discrete records

Use record separation $1\le t<m$ in ticks. Write $U_j(a,b)=\langle v_a,Q^{j-1}u_b\rangle$ and $p_{ab}=U_t(a,b)U_{N-t}(b,a)/Z$. Put bars over a table to average translations of the second label. With $\Pi_0$ the spatially invariant projection and $z_0(j)=\operatorname{Tr}(\Pi_0 Q^j)$, let $\epsilon(E)$ be the thermal probability for tick energies greater than $E\ge0$ under $Q^N/Z$. For $A\ge0,c>0$ and $d=m-t-1$,
$$
 \sqrt{\epsilon(E)}\le
 \sqrt{\Pr_p(\log(p/\bar p)>A)+e^{-c}}
                +e^{-dE}\sqrt{e^{A+c}z_0(2t+2)/Z}.                 \tag{5}
$$
Indeed truncate $U_t$ entrywise at $e^{A+c}\bar U_t$ to obtain $C$. The event $U_t>e^{A+c}\bar U_t$ has $p$-probability at most the quantity in the first radical, since $\sum\bar p\,U_t/\bar U_t\le1$ by orbit averaging. Use zero on null orbits. Form $R=\sum_{ab} C_{ab} u_a\otimes v_b$. By composition and averaging, pointwise
$$
      0\le R\le Q^{t+1},\qquad R\le e^{A+c}Q^{t+1}\Pi_0 .
$$
Thus $\|R\|_{\rm HS}^2\le e^{A+c}z_0(2t+2)$ by using one copy of each bound. Put $D=Q^{t+1}-R$. Positivity of the kernels gives
$$
      \|D Q^d\|_{\rm HS}^2
           \le\langle D Q^d,Q^m\rangle_{\rm HS}
           =\operatorname{Tr}(D Q^{N-t-1}).
$$
Expanding shows that the last expression divided by $Z$ is precisely the discarded fraction $\sum_{a,b}p_{ab}(1-C_{ab}/U_t(a,b))$, with zero terms at null entries. Finally project $Q^m=DQ^d+RQ^d$ on the right to the stated energies, use the triangle inequality and divide by $\sqrt Z$. This proves (5), including $d=0$. The [pressure and energy test](WILSON_WINDOW_QUANTILE.md) still requires quantitative control of the displacement likelihood and the indicated trace on the appropriate clocks.
