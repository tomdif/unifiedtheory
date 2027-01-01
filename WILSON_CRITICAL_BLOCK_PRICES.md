# A small replacement price at critical links beyond the quarter power

28 December 2026 · Analytic argument for review · [Quantitative moments](WILSON_QUANTITATIVE_MOMENT_ROWS.md) · [Ordinary bound](WILSON_SPARSE_PRICE_ERASURE.md) · [Charge application](WILSON_EXTENDED_CHARGE_COST.md)

## 1. Statement

Assume the hypotheses of [the quantitative rows](WILSON_QUANTITATIVE_MOMENT_ROWS.md#1-the-error-that-controls-all-three-rows), including (1) there with $\varepsilon=\beta^{-p}$ for a fixed $p>0$. Take $\log(16n/E)=O(\beta)$ and choose exponents
$$
       1/4<v<u<\min(5/16,p/2),\qquad 4u-1<d<\nu<1/4 .
$$
Tile the torus as in [the erasure argument](WILSON_SPARSE_PRICE_ERASURE.md#2-local-sums-with-the-original-wilson-law) with $t=\lfloor\beta^d\rfloor$. This is possible since the shortest period is greater than $4R+8$ and $1/R=O(\beta^{-p})$. Use the following lists of nonnegative marks:
* the ordinary plaquette prices $S_p=1-\operatorname{Re}U_p$, each at its base,
* the [replacement prices](WILSON_BOUNDARY_COOLING.md#1-the-price-retained-on-a-block) at tile centers together with the unmodified prices of all intertile faces at their bases,
* the face prices $(S_p-\delta)_+$ at their bases, for any fixed $\delta>0$.

Write $Z_r(i)$ for a sum of one such list in a Euclidean ball of radius $r$ about $x_i$, the marked link midpoint. Write $\mathbb E_a$ for expectation under the joint law $a_i^2\,d\mu/E$ and $\mathbb E_c$ for the corresponding law of the coefficients $c_i$ from [the color calculation](WILSON_CRITICAL_LINK_COLOR.md#1-necessary-form-of-the-response). For all fixed $C>0$ there is a $\kappa>0$ with
$$
 \begin{aligned}
     \mathbb E_a Z_{C\beta^\nu}+\mathbb E_c Z_{C\beta^\nu}
                                  &=O(\beta^{-\kappa})\quad\text{(ordinary)},\\
     \mathbb E_a Z_{C\beta^v}+\mathbb E_c Z_{C\beta^v}
                                  &=O(\beta^{-\kappa})\quad\text{(other two lists)}.
 \end{aligned}                                                       \tag{1}
$$
Constants can depend on the fixed tolerances and exponents. In particular the largest face price in the larger ball tends to zero in probability at a color-weighted root, although the total ordinary price there diverges in probability by [the action floor](WILSON_ROOT_ACTION_FLOOR.md).

## 2. A uniform cap on the test

For the ordinary list fix $\nu<u_0<1/4$ and use $L=\beta^{u_0}$, while for the two other lists use $L=\beta^u$. For each fixed large $B$ there is $K$ fixed with
$$
                              \Pr(Z_{8L}(i)>K)\le e^{-B\beta}        \tag{2}
$$
under the ordinary law at each prescribed root. For the first list use [the face Laplace estimate](WILSON_FACE_LAPLACE_ORDER.md#1-bound) at parameter $1/4$, since $L^4=o(\beta)$. For the second use [the torus bound (4)](WILSON_SPARSE_PRICE_ERASURE.md#2-local-sums-with-the-original-wilson-law). For the last list, exceeding $K$ requires at least $\lfloor K/2\rfloor$ distinct faces with price at least $\delta$ since each price is at most two. A union bound over subsets of that fixed size and the face estimate prove (2) by increasing $K$.

The deterministic sum in these balls is polynomial in $\beta$ since $P_t\le S$ on a tile. As $|a_i|\le2$ and $\log(16n/E)=O(\beta)$, taking $B$ sufficiently large makes all contributions below on the exceptional events exponentially small, even after the sum over roots and cofacial pairs and division by $E$. Thus we may cap scalar tests at $K$ and project vector tests to a ball of radius $2 K L$. These operations have Lipschitz constant one and leave the expressions unchanged whenever the relevant price bound holds. A neighboring root needs only a bounded enlargement of the support, covered in (2).

## 3. Interior contraction for ordinary prices

Write $y$ for the location and $P_y$ for the strength of a mark, allowing repetitions. For $16\le s\le L$ take a cutoff $\chi_s$ equal to one up to radius $s$, zero from $2s$ on and linear in between. Use the capped tests
$$
         f_i=\sum_y\chi_s(|x_i-y|)P_y,\qquad
         v_i=\sum_y(x_i-y)\chi_s(|x_i-y|)P_y .
$$
For the ordinary and excess face lists both tests have bounded Lipschitz constant in $U_i$, since only six incident faces can vary, all with bases within a fixed distance of $x_i$. Put $H(s)=\mathbb E_a Z_s(i)$ for the list in use. For $i\sim j$, outside the exceptional set, the difference $v_j-v_i$ is $d_{ij} f_i$ plus terms bounded by $C$ times the price in the annulus $s-2\le |x_i-y|\le 2s+2$. Indeed only the difference of cutoffs remains and the length multiplying it is at most $2s+2$. Multiply by $|a_i a_j|$ and use the sum of the two squares. The annulus about either root is contained in the region outside radius $s/2$ and through $4s$. Inserting in [the two row tests (5)](WILSON_QUANTITATIVE_MOMENT_ROWS.md#3-tests-of-size-growing-with-the-mesh), since $H(s)\le\mathbb E_a f_i$ up to the cap error, gives
$$
     H(s/2)\le C[H(4s)-H(s/2)]
                      +C_K\big(L\sqrt\varepsilon+\beta^{-1/40}\big)
                      +O(e^{-c\beta}).                              \tag{3}
$$
The identity uses all faces including those containing $i$. Omitting them without estimating the resulting inner error would not prove the required rate.

The additive error is $O(\beta^{-\kappa_0})$ with $\kappa_0>0$ since $u<p/2$. Move $C H(s/2)$ to the left to obtain a contraction by $\rho=C/(1+C)<1$ from $4s$ to $s/2$. Start at radius $L$ with $H(L)=O(1)$ by (2) and iterate in factors of eight to the last radius above $C'\beta^\nu$ for the ordinary list or $C'\beta^v$ for the excess list. There are at least a positive constant times $\log\beta$ steps. Monotonicity between radii proves both stated bounds for the $a$ law on these lists.

## 4. Interior contraction for the replacement price

For the tile and intertile list multiply $\chi_s$ in both tests by a cutoff zero up to radius $8t$, one from $16t$ on and linear in between. Work with $s\ge64t$. This makes the tests independent of coordinate $i$ because every mark whose definition uses $i$ is within $8t$. Hence the original version of the row tests applies with no regularity hypothesis on the minimum. The difference of inner cutoffs adds a cost at most $C H(20t)$, and in the comparison of $f_i$ with $Z_s(i)$ we lose at most the same amount. Since $P_t\le S$ on each tile, the price in that small ball is at most the ordinary price through radius $30t$. Its expectation is $O(\beta^{-\kappa})$ by §3 and $d<\nu$. Thus the same iteration from $L$ down to $C'\beta^v$ gives (1) on the tile list, first for the $a$ law. In particular no positivity property of the minimizer map under link resampling is needed.

## 5. Passing to the color-weighted measure

For every sum omitting marks within $8t$ on the tile list, or omitting the six incident faces on either face list, $|c_i|^2\le P_i a_i^2$ transfers the estimate directly up to the normalization $E/\sum_i\|c_i\|^2\to1$. Here $P_i$ is conditional expectation over the link and is distinct from a mark strength. For completeness, the conditional expectation of the incident price sum is at most $C$ times its current value plus $C/\beta$, uniformly:
$$
       P_i\sum_{p\ni i} S_p\le C\left(\sum_{p\ni i} S_p+1/\beta\right).
$$
Indeed this sum is $6-U_i\cdot\Sigma_i$. For staple length at least three the expected loss relative to the pole is $O(1/\beta)$, and for smaller length even the minimum is at least three. Since $c_i$ omits $i$, apply conditional Bessel to this conditional price expectation and then the pointwise bound. This proves the first line of (1) for $c$, and the omitted tile marks cost at most the ordinary sum through $20t$ in the same law. The excess faces are bounded by ordinary prices. This finishes (1).
