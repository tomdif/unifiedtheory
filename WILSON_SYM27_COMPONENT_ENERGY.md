# The action cost of a single region with arbitrary distant data

23 December 2026 · Proof for review · [Local classical comparison](WILSON_SYM27_CLASSICAL_LOCAL.md) · [Blended energy](WILSON_SYM27_BLENDED.md) · [New test](WILSON_SYM27_QUIET_TEST.md) · [Artificial cuts](WILSON_SYM27_EXCISIONS.md)

## 1. The quantity to localize

A sum bound on the cost of all defects would allow one region to pay for another. We need bounds on positive integrals over separate regions, even if the prescribed field around one of them has no global regular completion.

Use one doubling, the amended tests of the preceding note and the same constants as in the blended comparison. In the notation there write $U^0=\widehat U_i(V)$, and put
$$
       P_x(Y)=\sum_{\pi y=x}a_i(y;Y)+\alpha W_x^{\rm ord}(Y,V),
       \qquad a'_x=a_{i+1}(x;V),\qquad P^0_x=P_x(U^0).
$$
The ordinary pins at $Y=U^*$ are exactly the repaired pins. We use the one-step signed transfers of [§2 of the blended comparison](WILSON_SYM27_BLENDED.md#2-the-form-of-the-regular-comparison-used-here) with signs as in [the local identity (6)](WILSON_SYM27_CLASSICAL_LOCAL.md#33-relating-the-two-assignments-of-the-stationary-value). In particular
$$
 j_x=\sum_y(J_{yx}-J_{xy}),\qquad
 q_x=P_x^0-a'_x+j_x,\qquad
 |q_x|\le C K_s\mathbf1_D(x),\qquad
 |J_{xy}|\le C e^{-s d(x,y)} K_s E(V)(x).                             \tag{1}
$$
Here $D$ consists of sites with an output amplitude above a fixed regularity threshold, chosen larger than $(1+\epsilon)\tau$ and small enough for the regular comparison. $E$ sums squared amplitudes. We use $K_s$ for convolution by $e^{-s d}$. The bound on $q$ follows by local completion on the largest regular cube about $x$ and exponential tails, using boundedness for nearby violations. In particular $q=0$ at every base on a globally regular field. In (1) the $J$ can be periodized and $\sum_x j_x=0$. A pointwise bound on $P_x^0-a'_x$ by distance to irregularity would generally be wrong.

Use sets of input and output marks $\Gamma,\Gamma'$ **of the region being priced** and a set $T$ of designated free links. Set
$$
    A=\pi\Gamma\cup\Gamma'\cup\pi T,\qquad
    n=|\Gamma|+|\Gamma'|+|T|,\qquad N_L=B_L(A).
$$
Allow arbitrary geometry, with $n>0$. Consider input displacements supported in $N_J$, for a fixed $J$ larger than the decision and repair collars, and $L\ge 4J$ sufficiently large. A link belongs to a cell by projection of its fine base. Assume the following only within $N_{2L}$, with reading collars included.

* The relaxed transition hypotheses in [§4 of the new test](WILSON_SYM27_QUIET_TEST.md#4-the-energy-and-the-smooth-extension-of-a-free-event) hold, including the actual clearing, retention and selection at $\Gamma$. The repaired field is denoted by $Y$. The new centers have their witnesses. Outside the boxes of $\Gamma'$ the output amplitudes are at most $(1+\epsilon)\tau$. The input has amplitudes at most $\tau_*$ outside its boxes. In particular the cubic estimate has its small-pin hypothesis off the inherited boxes and the type $P$ sites.
* At each designated large link $|X_h|\ge r_1$ for a fixed $r_1>0$. This requirement can be dropped if $|T|$ is dropped from the conclusion. All displacements are relative to $U^0$ with principal angle at most $\pi$.

Outside that neighborhood no transition or regularity hypothesis is made. Define
$$
 \begin{split}
 \Delta_A(X)={}&\sum_{x\in N_L} q_x+\sum_x(P_x(Y)-P^0_x)\\
     &+\mathcal B_i(U,\Gamma)-\sum_y a_i(y;Y)
        -\left(\mathcal B_{i+1}(V,\Gamma')-\sum_x a'_x\right).
                                                                    \tag{2}
 \end{split}
$$
All sums may be taken on a torus. In infinite space each difference is taken at its base before summing. The differences involving changed links or marked tapers have exponentially summable tails. In particular the price in (2) is defined without assigning a cost to distant irregularities. If $N_L$ is the whole torus, (2) is exactly the full difference of actions in the blended comparison.

**Local inequality.** For fixed $J$ and all sufficiently large $L$,
$$
     \Delta_A(X)\ \ge\ c\left(n+\sum_h |X_h|^2\right)
                             - C_J n e^{-c' L}.                       \tag{3}
$$
The constants $c,c'>0$ are uniform in volume, step and $n$. The constant $c$ can be chosen independently of $J$ once the thickness of the surrounding comparison region is allowed to increase. The conclusion concerns action. It is separate from a bound on the integral with its normalization.

## 2. Weighted stability with finite displacements

Let $\rho=\rho_{\Gamma'}=\exp[-\mu(d(\cdot,\Gamma')-R)_+]$, with zero for the empty set, and $\chi=1-\rho$. The fixed isolation radius is $12R$. Let $\Omega=\Omega_\chi$ be the oscillation convolution of the blended estimate. Work in the fixed cell tree gauge also after repair, by gauge transformations fixing every retained root. The displacement $X^Y$ from $U^0$ then vanishes outside $N_{J+C}$, and differs from $X$ on only $C|\Gamma|$ links. Put $E_x^*=\sum_{\pi y=x}E_y(Y)+W_x^{\rm ord}(Y,V)$. We claim
$$
 \begin{split}
 \sum_x\chi(x)(P_x(Y)-P_x^0)
 \ \ge\ & c_1\sum_h\chi(\pi h)|X^Y_h|^2
       -C\sum_x\Omega(x) E_x^*\\
     &-C e^{-s_3 R}|\Gamma'|-C_J n e^{-s_4 L}.                         \tag{4}
 \end{split}
$$
Here $s_3$ can be taken independent of $\mu,R$ as in (9) of the blended comparison. We explain how to use [the centered proof of stability](WILSON_SYM27_CLASSICAL_LOCAL.md#32-weighted-stability-around-this-field) without its global charge for the distant part of $D$.

Split $D$ into $D_1$ in the boxes of $\Gamma'$ and $D_2$ outside $N_{2L}$. All finite pin stencils that can change are within $N_{J+C}$ with an enlarged fixed $C$. At those with positive weight and at the stencils needed to recover a positive-weight changed link the stationary pins are smooth. This uses $R$ much larger than the fixed box and stencil radii. Elsewhere a pin with both values equal is omitted from the difference, including at a singular center. In particular one need not set $\chi$ to zero at $D_2$ and incur an extra oscillation cost there.

For the centered elementary squares and the changing pins, the recovery estimate in the cited proof need be summed only over links with nonzero $X^Y$. It gives the same positive term in (4) after absorbing the small regularity multiple of the quadratic form. Moving weights costs $C\sum\Omega E^*$ by $|X_h^Y|^2\le C K_s E^*(\pi h)$ and the two convolution inequalities in §2 there. The signed and counter terms have the same small second-derivative rows on all fields. For the remaining nonlocal positive squares the regular part of the centered lower bound is unchanged. Its error from the reference defect is bounded by
$$
   C\sum_x \chi(x)(K_s\mathbf1_D)(x)
                      \sum_h e^{-s d(x,\pi h)}|X_h^Y|^2 .             \tag{5}
$$
Indeed the squared transport is expanded at the reference, retaining the quadratic square of its change or discarding it for a lower bound. The possibly negative remainder contains its reference vector times the path remainder. The reference vector is bounded by the small regular part plus the convolution in (5), by retaining the faces in the reference path estimate. For a base close to a rough site the bounded reference vector obeys the same bound after enlarging $C$. For $D_1$ use boundedness of the inner sum and $\chi=0$ throughout distance $R$ from the centers, giving $C e^{-s_3R}|\Gamma'|$. For $D_2$ sum first in $x$, using the support of $X^Y$. This gives $C_J n e^{-s_4L}$ with a reduced exponent. Dropping the inner sum for $D_2$ would lose the result.

On restoring the linear terms move the weight to the varied link, again at cost $C\sum\Omega E^*$ by the marked first derivative estimate there. For each changed link of positive weight all incident pin derivatives can be restored, even from bases of zero weight. Terms of zero link weight need no restored derivatives. The remaining gradient bound is
$$
           C\sum_{h:\ X^Y_h\ne0}\chi(\pi h)|X^Y_h|
                                    (K_s\mathbf1_D)(\pi h).
$$
The same split of $D$ bounds this by the last two errors of (4). This proves (4), retaining part of the original positive quadratic coefficient. The proof only needs the estimate with singularities excluded at the stationary value of pins that are actually differentiated. A competing pin value can be arbitrary.

## 3. The cancellation outside the region

Write $M(\Gamma')=\sum_{z\in\Gamma'}(\eta+\lambda l_{\Gamma'}(z))$ and similarly for $\Gamma$. Substituting (1) and the definition of $\mathcal B_{i+1}$ gives the exact identity
$$
 \begin{split}
 \Delta_A={}&\sum_x\chi(x)(P_x(Y)-P_x^0)
    +\sum_x\rho(x)P_x(Y)
      -d\sum_{x\in G'}\rho(x)\Phi_x(V)-dM(\Gamma')\\
   &+\mathcal B_i(U,\Gamma)-\sum_y a_i(y;Y)\\
   &+\sum_x(\mathbf1_{N_L}(x)-\rho(x))q_x+\sum_x\rho(x)j_x .
                                                                    \tag{6}
 \end{split}
$$
The last transfer sum costs at most $C\sum\Omega E^*$ by the difference of the two endpoint weights, (1), the all-field inequality $E(V)\le C\,N E^*$ for a fixed-stencil sum $N$, and convolution. For the $q$ term inside $N_L$ use (1). The $D_1$ part costs $C e^{-s_3 R}|\Gamma'|$ and the $D_2$ part $C n(1+L)^4 e^{-sL/2}$. Outside $N_L$ use $|q|\le C$ and $\sum_{x\notin N_L}\rho(x)\le C_{\mu,R}|\Gamma'|e^{-\mu L/2}$ for large $L$. Thus the total errors here have the form in (4), reducing the exponent in $L$ after the taper is fixed. When $\Gamma'$ is empty, both $\rho$ terms vanish and only the distant part of $q$ can occur.

## 4. Allocation in the smaller region

The weighted cubic bound (10) of [the blended comparison](WILSON_SYM27_BLENDED.md#4-two-weighted-inequalities-for-the-same-step) holds here up to $C_{\mu,R}n e^{-c'L}$, with the new type $F$ price. Indeed perform the superlevel integrations only for $t\ge e^{-\mu(L/2-R)}$, taking $L>2R$. Every set used with its input and pin collars then lies inside $N_{2L}$. On extending the integrated weights back to $\rho,\rho_H$, the change for bounded site prices is at most
$$
       C\sum_x \min\{\rho_H(x),e^{-\mu(L/2-R)}\}
                         \le C_{\mu,R}|\Gamma'|e^{-\mu L/4}
$$
after increasing the constant, or reducing the exponent to absorb polynomial factors. Split the sum inside and outside distance $L/2$ from $\Gamma'$. This also bounds the restored type $F$ price. With empty $\Gamma'$ the inequality is vacuous.

Insert (4) in (6) and apply this cubic estimate multiplied by $d$. The remaining comparisons are exactly those in [§5 of the blended proof](WILSON_SYM27_BLENDED.md#5-paying-for-the-regular-action-repairs-and-neighboring-marks) within $N_L$. In detail the pin coefficient has surplus at least $\alpha\rho/4$ apart from the near oscillation error. The difference of the two input regular weights $\theta_--\chi$ is nonnegative, at least $\rho/2$ outside distance $3R/4$ from $\Gamma'$. There it multiplies $a_i-d\Phi\ge3c_0 E/4$. It pays for the enlarged $\rho_H$ and the oscillation error for small fixed $\mu$. At smaller distances the total oscillation is already $O(e^{-s_3R}|\Gamma'|)$. The replacement of the repaired field and retained-center tapers by the original input and all centers uses the clearing price on the $4R$ neighborhoods and the summable tails beyond $2R$. All of these are local estimates. Outside $N_L$ any comparison that would have used the smallness or sign of $\Phi$ can instead be bounded absolutely. Indeed the terms left after matching the ordinary prices there are multiplied by input or output tapers, by $\rho_H$, by $\Omega$, or are tails from changed links. Each costs in total at most $C_J n e^{-c'L}$ there. The clearing and nearest-neighbor allocations themselves are inside the fixed collars.

This leaves the same mark reserve $c_3(R+1)^{-5} e^{-\mu(R+1)}(|\Gamma|+|\Gamma'|)$ up to a fixed factor and the stated errors. As before take $\mu<s_3/2$ and then $R$ large to pay the near errors. The constants multiplying $e^{-s_3R}$ came only from the fixed comparison and oscillation bounds. Remove the weight on the displacement term using $\sum_h \rho(\pi h)\le C_{\mu,R}|\Gamma'|$, and replace $X^Y$ by $X$ using the number of changed links. A sufficiently small fraction of the displacement term suffices in both operations. Finally keep half of this fraction on $T$ for $r_1^2|T|$. This proves (3).

## 5. Stability under local evaluation

The following conventions avoid a differentiability problem at a rough pin. In (2) **combine** the stationary pin in $q$ with its subtraction in $P(Y)-P^0$ inside $N_L$. Only the actual pin remains there. Outside $N_L$ the pin difference is zero. Thus (2) does not require any approximation to a singular polar map.

One can replace the link centers at which the physical input is written by clipped finite-range approximations with uniform error $\delta$ in chord. Keep the actual links in $N_J$ including all decision, repair and possible singular stencils. In the proof of (3) interpret their displacements relative to the true centers. Their radial distances change by at most $C\delta$, by the bi-invariant angular metric. In particular a fixed threshold for a large link need only be reduced by half. Outside $N_J$ use the true stationary field for (3). Across the boundary the changing pin stencils must be regular, as they are for cuts in a small-displacement collar. To evaluate the expression locally use the approximate stationary field instead outside $N_J$ where required. On $N_L$ the change in the ordinary and tapered input prices, the output prices and the transfers costs at most $C n(1+L)^4\delta$ if the corresponding value approximations are accurate to $\delta$. This uses absolute derivative rows for the clipped actions and Lipschitz bounds for the varying pins. At possible singular stencils keep the actual pin computed from the actual input. The common mark charges remain unchanged. Beyond $N_L$ discard the tails of the changes and tapers at cost $C_J n e^{-c'L}$. These estimates also follow by combining the two sums in (2) there before discarding the tails. No comparison of the outcomes of two nearby indicator tests is required.

The result needed for integrating a component is (3) on each artificial cut field $X^I$ of [the excision argument](WILSON_SYM27_EXCISIONS.md#4-comparing-across-an-artificial-cut). Take $J$ larger than all the finitely many cut radii. By (3) of the new test, changing the ordinary small links beyond the cut to the stationary field preserves the relaxed assumptions on the patch. For an extended free event this assertion uses only the relaxed bound on $Q$ and the no-failure pin condition. With a common large collar, the local action cost is consequently available on each cut separately. Comparing the integrated exterior to its own normalization is still necessary.
