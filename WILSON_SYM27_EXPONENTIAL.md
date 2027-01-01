# Weak-coupling reduction on a first exponential range of four-volumes

23 December 2026 · Research proof for review · [Initial polynomial result](WILSON_SYM27_POLYNOMIAL.md) · [Smooth transport](WILSON_SYM27_SMOOTH_TRANSPORT.md) · [Fluctuation response](WILSON_SYM27_RESPONSE.md) · [Local remainder with cuts](WILSON_SYM27_EXACT_STEP.md)

## 1. Result and limitations

Use the original $SU(2)$ integral on a four-dimensional periodic rectangular Wilson lattice with probability Haar,
$$
  Z_0=\int e^{-B S_W(U)}dU,\qquad S_W(U)=\sum_p(1-\operatorname{Re}U_p).
$$
All the reductions below depend on the analytic arguments in the linked notes, including the uniform stationary construction and its interpolation estimates, the marked deterministic comparison and the new real response bounds. They have not been formalized. Here we spell out their implication for the original integral, including the scale reached and the smallness restriction on the exponent.

Fix finite $\alpha\ge4$ and an integer $P\ge24$. Use the volume-independent running prescription of [the finite-order calculation](WILSON_SYM27_FINITE_ORDER.md), with $b_0=B$, and the additional constants and functions of [(5) in the local remainder proof](WILSON_SYM27_EXACT_STEP.md#3-matching-and-defining-the-recursion). For ordinary sym27 steps use the normalized radial pin of coefficient $\alpha b_i$ on passing from $i$ to $i+1$. Write $M_i=M_0/16^i$, $m_i=m_0/2^i$ for site count and shortest period. Require all indicated divisions of the periods to be exact. Put
$$
 \begin{aligned}
  K_0^*&=1,\\
  K_{i+1}^*&=K_i^*\,\mathcal N_{b_i}
                  \exp[-M_{i+1}(c_i(b_i)+d_i^{\rm rem})],\\
 \mathcal N_{b_i}&=w(\alpha b_i)^{-4M_{i+1}}
            (2\pi^2)^{-49M_{i+1}}(2\pi/b_i)^{147 M_{i+1}/2},
 \quad w(a)=\int e^{-a(1-\operatorname{Re}Z)}dZ .
 \end{aligned}                                                        \tag{1}
$$
For a fixed small regular terminal domain $\mathcal R_\delta$ define
$$
     Z_k^*=\int_{\mathcal R_\delta}
        \exp\left[-b_k A_k(V)-D_k(V;b_k)-\sum_y f_{k,y}(V)\right] dV,
     \qquad
     Z_k^{\rm reg}=\int_{\mathcal R_\delta}e^{-b_k A_k-D_k}dV.         \tag{2}
$$
The domain requires every face amplitude $(1-\operatorname{Re}V_p)^{1/2}\le\delta$. Error densities are evaluated on the periodic lift. The action $A_k$ is the full stationary action. The end action is in general different from a single plaquette law at $b_k$.

**Claim.** There are constants $\epsilon,c,C>0$ such that, for $B\to\infty$,
$$
       M_0\le e^{\epsilon B},\qquad
       m_k/\log B\longrightarrow\infty,\qquad
       M_k\log B=o(B)                                                  \tag{3}
$$
imply
$$
 \boxed{\ \left|\log Z_0-\log K_k^*-\log Z_k^*\right|
                       \le C(e^{-cB}+M_k e^{-c m_k}) .\ }              \tag{4}
$$
The same bound, with adjusted constants, applies to the total variation distance between the **ordinary** final noisy field and the normalized law of $Z_k^*$. Replacing $Z_k^*$ and its law by the versions without $f_k$ costs at most $C M_k B^{1-P}$. In particular this last error is $o(B^{2-P})$. The probability of any mark or any excursion beyond a sufficiently small fixed displacement tube in the modified auxiliary history is bounded by $C e^{-cB}$.

For instance take the final sides comparable to $\log^2 B$ and take $k=\lfloor c_1 B\rfloor$ with any fixed $0<c_1<\epsilon/\log16$. Then $m_0$ grows exponentially and there are linearly many scale steps. For any fixed desired inverse power $q$ one may choose $P>q+2$ as well, before choosing the exponent in (3). The estimates require no growth bound on the constants as $P$ increases.

The exponent here is **existential and may be extremely small**. Both the assumption $b_i\asymp B$ and the upper bound on the number of opportunities for a fixed small tube excursion are essential to this argument. This is not an estimate at the physical correlation scale. In particular (4) is not a proof of a mass gap.

## 2. Keeping the running parameters large

First allow $k\le c_2 B$ with $c_2$ small and all periods sufficiently large. The leading increments in the prescription are uniformly bounded in depth. At fixed $P$ the higher increments are uniformly $O_P(1/b_i)$. By induction one can fix $c_2>0$ so
$$
                       B/2\le b_i\le 2B
                        \qquad(0\le i\le k).                           \tag{5}
$$
All the one-step constants can now be fixed for this interval, independently of $\epsilon$. In particular by the [response argument, §7](WILSON_SYM27_RESPONSE.md#7-consecutive-steps) we have $J(f_i)+|d_i^{\rm rem}|\le C B^{1-P}$, with the additional terms determined on the cover. The one-loop sum gives
$$
 b_k=B-\frac{11\log2}{3\pi^2}k+O_P(1)
     = B-\frac{11}{12\pi^2}\log(M_0/M_k)+O_P(1) .                     \tag{6}
$$
Only the boundedness of the increments is needed for (5). For (6) one uses the separate calculation of the coefficient and $\sum_{i<k}1/b_i\le2c_2$.

## 3. The two envelopes

Start the marked rule with the Wilson density and the deterministic initial marks. Every transition preserves the total integral, regardless of its marks. Denote the unnormalized density relative to product Haar and counting measure by $\nu_i(V,\Gamma)$. Put
$$
       E_j=C\sum_{i<j} M_{i+1}
                                (e^{-c_3 b_i}+e^{-c_3 m_{i+1}}) .     \tag{7}
$$
By (1) of the [local remainder proof](WILSON_SYM27_EXACT_STEP.md#1-statement),
$$
                  \nu_j(V,\Gamma)\le K_j^* e^{E_j-L_j(V,\Gamma)}
                                                                       \tag{8}
$$
on all admissible states. At the input, use the initial bound on $\mathcal B_0$ and $D_0=f_0=0$. For the induction integrate the majorizing density with the positive transition and sum over input marks. The latter costs at most $(1+e^{-c b_i})^{16M_{i+1}}$, accounted for in (7) by reducing $c_3$ if necessary. The order-one comparison errors localized to the marks have already been absorbed in the reserve of the cut estimate.

The subdensity for an event of nonempty input marks, nonempty output marks or one or more exceptional free coordinates on a particular transition satisfies (8) at every subsequent time with an extra factor $C e^{-c_4 b_i}$. Indeed one retains half of the corresponding suppression before the two set sums. The same proof applies to any smaller fixed displacement threshold by adjusting the constants in the cut estimate.

On the terminal regular domain one has
$$
       \nu_k(V,\varnothing)\ge K_k^*
            \exp[-E_k-b_k A_k(V)-D_k(V;b_k)-\sum_y f_{k,y}(V)] .       \tag{9}
$$
For this estimate restrict the backward choices on all steps to entire small tubes at the ordinary stationary interpolations. They can all be taken with a common positive radius. As in [the polynomial reduction, §3](WILSON_SYM27_POLYNOMIAL.md#3-a-lower-envelope-on-the-final-regular-domain), the maximum face amplitude contracts at the end of a fixed group by a factor at most $1/2$ for zero displacements and changes by at most $C r'$ for displacement bound $r'$. The intermediate amplitudes and pin errors are bounded by a constant times the terminal amplitude in the group plus $C r'$. Take $\delta$ and $r'$ sufficiently small for all decisions to be the ordinary empty-mask decisions including incomplete end groups. All input extensions agree with their regular versions there. The lower tube estimate of the local remainder proof then applies successively to every allowed later history. The input tree gauges have unit integral. This proves (9) without requiring one-step invariance of a maximum curvature condition.

## 4. Summation and normalization

By (5), the geometric progression of $M_i$ and the exponential decay at larger periods,
$$
          E_k\le C\big(M_0 e^{-c_3 B/2}+M_k e^{-c_5 m_k}\big).         \tag{10}
$$
In the winding term sum $16^j e^{-c_3 2^j m_k}$ over $j\ge0$. Now choose $0<\epsilon<\min(c_2\log16,c_3/4)$. Since $16^k\le M_0$, (3) implies $k\le c_2 B$ and the first term in (10) is at most $C e^{-c_3 B/4}$. In particular $E_k=o(1)$, and in fact it is smaller than every fixed inverse power of $B$.

On the complement of the terminal regular empty-mask domain one has $S_W(V)+|\Gamma|\ge\min(\delta^2,1)$. By the coercivity of $\mathcal B_k$, the bounded corrections per site and the total number of masks, the integral there is bounded above by
$$
                     K_k^* e^{E_k+C M_k-c_6 B}.
$$
On the other hand $Z_k^*\ge\exp(-C M_k\log B)$ by Haar caps of radius a sufficiently small constant times $B^{-1/2}$ on all final links and the regular upper bound on $A_k$. Thus the outside contribution divided by the lower bound from (9) is exponentially small by (3). Integrating (8)–(9) gives (4), also when the number of steps is zero by direct comparison. On the regular part the unnormalized density ratio to the comparison with $K_k^*$ is between $e^{-E_k}$ and $e^{E_k}$. This proves the total variation statement for the modified field by normalization.

For a bad event apply the improved subdensity estimates and the same terminal split, then take a union over $k=O(B)$ steps. The result is exponentially small. Couple the ordinary and modified histories with identical starting links and identical radial errors up to the first mark. They coincide if there is no mark, proving the ordinary-field assertion. One may assign arbitrary unit centers on null singularities of the polar map. If necessary when $k=0$, initial marks are handled by the same terminal split. Finally $\sup|\sum_y f_{k,y}|\le C M_k B^{1-P}$ on the regular set, which gives the claimed replacement error in the log and in normalized total variation.

## 5. Transfer-pressure consequence

Take two compatible four-tori of sides $(N,N,N,s)$ and $(N,N,N,v s)$ with fixed integer $v\ge2$, both satisfying (3) with the same $B,k$. The logarithms of every factor in (1) are proportional to the site count at that step, with identical coefficients including $d_i^{\rm rem}$. They cancel exactly. Thus for the original Wilson integrals
$$
 \begin{split}
  v\log Z_B(N,s)-\log Z_B(N,vs)
   &=v\log Z_k^{\rm reg}(N,s)-\log Z_k^{\rm reg}(N,vs)\\
   &\quad+O_v(e^{-cB}+M_k e^{-c m_k}+M_k B^{1-P}) .                  \tag{11}
 \end{split}
$$
On the right the arguments denote the terminal shapes obtained by dividing the indicated sides by $2^k$; the error uses the larger volume and smaller minimum period. This comparison does not assume positivity of a transfer operator for the terminal action. No unknown extensive constant appears in (11).

The weak-coupling pressure on such a shape can therefore be studied on a much smaller regular torus if the analytic inputs check out. The terminal coupling is still large. At the rate in (6), a formal change of $B$ by order $B$ all the way down to bounded coupling would require $\log(M_0/M_k)$ near $(12\pi^2/11) B$. Neither (5) nor the smallness condition in (10) allows that inference. In particular this calculation gives no theorem on the distribution of fields after reaching an interacting infrared regime, or on continuum reconstruction.


## Checks and continuation

The [Lean deductions](UnifiedTheory/Audit/WilsonSmoothFlow.lean) and [axiom audit](scripts/CheckWilsonSmoothFlow.lean) include a finite iteration bound for the coupled quadratic response and contracting norm, the winding sum, the exponential volume allowance and shape cancellation. The required analytic inputs are external to the Lean file. The [separate calculation for decreasing couplings](WILSON_SYM27_RUNNING_ERROR.md) extends the regular error control and the single-step comparisons, with a pressure estimate per initial site, to a fixed sufficiently large threshold. It does not extend (4) to that full range.
