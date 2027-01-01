# A four-dimensional form bound on the bare and sampled Wilson laws

27 December 2026 · Proof for review · [Signed box theorem](WILSON_SIGNED_BOX_PROBABILITY.md) · [Spectator detours](WILSON_SPECTATOR_DETOURS.md) · [Gradient consequence](WILSON_EXPONENTIAL_GRADIENT_RESIDUAL.md)

## 1. The original Wilson law

Let $U$ have the ordinary $SU(2)$ Wilson law with coefficient $b$ on a four-dimensional periodic rectangle. Fix axes $\mu\ne\nu$ and deterministic real $|c_x|\le1$. For $0<\epsilon\le1$, $1\le L\le c\epsilon\sqrt b$ integral, and all periods at least $\max(2,L)$, partition into boxes $\Lambda$ with sides in $[L,2L]$. There are indicators on the field with auxiliary noises such that for **all** adjoint vector fields $h,k$,
$$
 \begin{aligned}
  \left|\sum_x c_x\operatorname{Im}U_{x,\mu\nu}\cdot(h(x)\times k(x))\right|
    &\le \epsilon\sum_{f=h,k}(\mathcal D_U(f)+L^{-2}\|f\|^2)
                     +C\sum_\Lambda J_\Lambda
                                     (\|h\|_\Lambda^2+\|k\|_\Lambda^2),\\
 \Pr(J_\Lambda=1\text{ for all }\Lambda\in S)&\le e^{-c\epsilon^2 b|S|}.
 \end{aligned}                                                        \tag{1}
$$
Here $\mathcal D_U$ includes **all four directions**, and we can even keep only bonds internal to the partition. The sum over $f$ includes both terms with multiplicity. Indicators can be taken on $U$ itself by marking failure of the deterministic local form test on the box. In particular these are simultaneous tests on four-dimensional regions and the rate at $L$ of order $\sqrt b$ for fixed allowance is exponential in $b$.

Use $\mu$ as time and a fixed spectator direction $\lambda\ne\mu,\nu$. Test the $\nu$ links with one color of origins in the $\lambda$ coordinate at a time, using at most three colors, adjacent sites different, as in [the detour construction (2)](WILSON_SPECTATOR_DETOURS.md#1-bare-wilson-curvature). On that crossing take $\widehat Z$ on untested links and the three-link detours of $\widehat Z$ on tested ones. These are spatial transports determined solely by the untested noisy midpoints. Use the actual time transport between successive initial frames. The symmetric matrix on $f=(h,k)$ with upper-right block $-[c_x F_x]_\times/2$ and lower-left block its transpose gives the stated scalar triple product on the color, where $[v]_\times w=v\times w$. Set the other coefficients to zero.

Apply [the box estimate (1)](WILSON_SIGNED_BOX_PROBABILITY.md#1-statement) with allowance $\epsilon/12$. Change the spatial differences back to $U$ as in the detour construction. They cost twice the original-link difference form and bounded nonnegative multiples of the spatial discrepancy squares at incident bonds times endpoint norms squared. The discrepancy squares satisfy [the simultaneous price bound (5)](WILSON_SPATIAL_FORM_BOUND.md#4-nonnegative-costs-on-the-same-scale) with constant $K$ absolute. Indeed they are at most four, and the three-link detour and normalization bound majorize them by bounded sums of original spatial and temporal face chord squares and $|\zeta|^2/b$, with bounded multiplicities throughout the torus. Apply [the joint face estimate (1)](WILSON_STACK_ENERGY_MOMENTS.md#1-keeping-the-spatial-sum-in-the-moment-inequality) and the independent Gaussian integral. Pay for this nonnegative potential with allowance $\epsilon/6$ by [the simultaneous unsigned estimate](WILSON_SIGNED_BOX_PROBABILITY.md#4-two-variants), decreasing the length constant. All comparisons hold on each box separately, including when a detour uses an external link.

On boxes where every test succeeds, sum over colors to get the first term of (1) on that box. Mark failure of this local inequality with internal bonds, a measurable condition on $U$ alone by the matrix criterion. On a failure use the elementary bound by endpoint squares. For simultaneous failure in $S$, assign one failed test to each box. For each fixed assignment apply Hölder to the events grouped by test, using the joint estimate for boxes assigned the same test. There are at most six tests, and at most $6^{|S|}$ assignments. Decrease the length constant so $\epsilon^2 b$ is large enough to absorb this count. This proves (1).

## 2. Through normalized observations

Use the [sampled stack, parameters and gauge conventions](WILSON_SIGNED_COARSE_CURVATURE.md#1-result-and-setup) with $N=2^J$, $J\ge1$, and final field $V$. Fix an allowance $0<\epsilon\le1$ with $\epsilon^{-1}$ bounded by a prescribed polynomial in $N$. Take $b\ge P$ and $1\le L\le\sqrt b/P_0$, $L$ integral, for sufficiently large polynomials $P,P_0$ in $N$. Fine periods are divisible by $N$ and at least $\sqrt b$. For any final partition into boxes of sides in $[L,2L]$, and deterministic $|c_x|\le1$, there are weights $W_\Lambda(V)$ such that
$$
 \begin{aligned}
  \left|\sum_x c_x\operatorname{Im}V_{x,\mu\nu}\cdot(h(x)\times k(x))\right|
      &\le\epsilon(\mathcal D_V(h)+\mathcal D_V(k))+
                \sum_{\Lambda}(P/L^2+W_\Lambda)
                                       (\|h\|_\Lambda^2+\|k\|_\Lambda^2),\\
  0\le W_\Lambda &\le P,\qquad \mathbb E W_\Lambda\le P e^{-b/P}.
 \end{aligned}                                                        \tag{2}
$$
In addition, for any subset of boxes $S$, after increasing $P$ if needed,
$$
              \mathbb E\exp\left(\frac bP\sum_{\Lambda\in S} W_\Lambda\right)
                              \le \exp\left(|S|e^{-b/P}\right).         \tag{3}
$$
All bounds are for actual sampled fields, and the form comparison is simultaneous in $h,k$.

To see this, use [the signed expansion and moving of tests §§2–4](WILSON_SIGNED_COARSE_CURVATURE.md#2-linear-identities-on-a-bounded-neighborhood) and [the unsigned price bookkeeping in the detour argument §2](WILSON_SPECTATOR_DETOURS.md#2-coarse-law). Here are the details of applying the new comparisons.

* The first-order expansion on ordered patches gives bare imaginary faces and centered pin errors with transported tests. Move both tests to the starting cell of each such term, reserving a quarter of the allowance for the differences. The remaining coefficients are deterministic and there are polynomially many lists with polynomial amplitudes. In the simultaneous section extend each test by copying it to the finest sites of each final cell, then undo the gauge on those vectors.
* For a final box with sides $n_i$, tile its fine preimage by $N^4$ boxes with the same site counts $n_i$ along the axes, using fine units. For each bare list apply (1) to this fine partition. For each pin list use [the conditional variant of the box theorem](WILSON_SIGNED_BOX_PROBABILITY.md#4-two-variants) on the same partition with the finest connection given, conditionally on all levels earlier than the pin. The joint linear exponential estimate there follows from conditional independence, symmetry and the squared pin price inequality in [the signed expansion §2](WILSON_SIGNED_COARSE_CURVATURE.md#2-linear-identities-on-a-bounded-neighborhood), filling unused sites with zero. Each list is divided first by its polynomial coefficient bound. The tests can depend on the complete sample.
* Copying costs $N^4$ in total squared norm and at most $2N^3$ times the final difference form plus a sum of squared deviations from the lift at the incoming finest links times endpoint squares. Take inverse-polynomial allowances small enough that these signed comparisons use a further quarter of $\epsilon$ for differences. Choose $P_0$ large enough for all the length restrictions after fixing the allowances. All exceptional weights here are supported on the actual fine boxes and can be paid for by their enclosing final boxes.
* The remaining unsigned coefficients come from the Taylor remainders, squared signed amplitudes when moving the tests and the deviations just described. Each is bounded by a deterministic combination of squared lift deviations, squared face chords and pin prices with polynomial row and column sums. The [joint stack bound §1](WILSON_STACK_ENERGY_MOMENTS.md#1-keeping-the-spatial-sum-in-the-moment-inequality) gives the simultaneous price bound with polynomial $K$. Use the unsigned estimate on the final partition, with the remaining half of $\epsilon$ divided as needed. This costs at most another $P/L^2$ and exceptional weights on those boxes.

On the joint sample take the union indicator $I_\Lambda$ of the failures charged to a final box. The number of choices per box is polynomial, say at most $D$, including all fine positions within the box. For simultaneous failure in $S$ and a fixed choice at each box, group by test list and apply Hölder with at most $D$ factors to the joint tails for the disjoint boxes of each list. Marginalization preserves each list's bound. Sum over at most $D^{|S|}$ choices. Increasing the threshold on $b$, this proves
$\Pr(I_\Lambda=1\text{ for all }\Lambda\in S)\le e^{-b|S|/P_1}$ for some polynomial $P_1$.
Take $W_\Lambda=P_2\mathbb E[I_\Lambda\mid V]$ with $P_2$ covering all exceptional costs. The deterministic comparison is preserved by conditional expectation in matrix order. For $t\ge0$ expansion of the product gives
$$
 \mathbb E e^{t\sum_{\Lambda\in S} I_\Lambda}
    \le (1+(e^t-1)e^{-b/P_1})^{|S|}.
$$
Use conditional Jensen and $t=b P_2/P\le b/(2P_1)$ to prove (3), taking $P$ sufficiently large. The polynomial choices can all be made before the final lower bound on $b$.

## 3. General localized covariant matrices

Under the two [Taylor hypotheses for $R(V)$](WILSON_COVARIANT_TAYLOR_FORM.md#1-reduction-to-a-signed-first-variation) one has with the same conventions
$$
 \boxed{\displaystyle
        |\langle a,R(V)a\rangle|\le\epsilon\|D_V a\|^2+
          \sum_\Lambda(P/L^2+W_\Lambda)\sum_{x\in\Lambda,i}|a_i(x)|^2,} \tag{4}
$$
with the bounds of (2) and (3) for new weights.

Use the [Taylor expansion in row frames and repetition argument](WILSON_COVARIANT_TAYLOR_FORM.md#2-taylor-expansion-in-a-separate-frame-at-each-row). As in [the detour version §3](WILSON_SPECTATOR_DETOURS.md#3-general-covariant-taylor-forms), reserve one third of the allowance for moving the tests. The unsigned remainders are controlled by a polynomial exponential convolution of squared final face chords with polynomial row and column sums. Apply the unsigned estimate on the final partition with the next third. For the signed terms use (2) on the finite list indexed by two component directions and the face orientation with allowances sharing the last third after the uniform coefficient bounds. The tests and the nonnegative convolution bound are on the original torus and work for every repetition. The deterministic truncation error tends to zero. Combining the indicators before taking conditional expectation, as above, proves the asserted joint weight bound. No independence of the different directions is required.
