# Vanishing total Wilson action around an energy-weighted link

28 December 2026 · Analytic proof for review · [Earlier fixed-radius result](WILSON_CRITICAL_WILSON_FLATNESS.md) · [Growing test](WILSON_GROWING_MOMENT_TEST.md) · [Charge bound](WILSON_LOGARITHMIC_CHARGE.md)

## 1. Scale of the conclusion

Use the full torus hypotheses of [the fixed-radius result](WILSON_CRITICAL_WILSON_FLATNESS.md#1-a-wilson-specific-conclusion-on-large-tori) including the critical ratios, $|h|\le1$ and $\log(16n/E)=O(\beta)$. Assume in addition $\sqrt\beta=O(R)$, as on the physical sequences of interest. Write $S_p=1-\operatorname{Re}U_p$ and $S(B_s(i))$ for the sum over plaquettes based within distance $s$ of link midpoint $x_i$. Use $a_i=Q_i h$ and $E=\sum_i\|a_i\|^2>0$. Then for every $0<\theta<1/4$,
$$
              \boxed{\displaystyle
         \frac1E\sum_i\mathbb E\, a_i^2 S(B_{\beta^\theta}(i))
                                                   \longrightarrow0.}  \tag{1}
$$
The sum here has no factor $\beta$ and no volume divisor. For the color coefficient $c_i=P_i(\xi_i a_i)$ the same holds replacing $a_i^2$ by $|c_i|^2$. The neighborhood grows in lattice units and is still shrinking in physical units when $\beta$ is logarithmic in the inverse mesh.

## 2. A uniform bound on larger boxes

Put $L=\lfloor\beta^{1/4}\rfloor$. The [simultaneous Laplace estimate](WILSON_FACE_LAPLACE_ORDER.md#1-bound) at weight $1/4$ implies, for any fixed $C_0$, that the probability for a given $i$ of $S(B_{C_0 L}(i))>M$ is at most
$$
                       \exp(-\beta M/4+C_1 L^4).
$$
We can take $M$ a sufficiently large constant to make this at most $\epsilon$ with $n^2 L^{20}\epsilon=o(E)$, by the logarithmic hypothesis and $E\le n\cdot 4$. In particular
$$
              \sum_i\mathbb E\,a_i^2 S(B_{C_0 L}(i))=O(E)            \tag{2}
$$
by the deterministic bound on the sum on the exceptional event. We may also omit all faces touching either of two prescribed links when defining a bad event, making it exterior to those two links. On the complementary exteriors the full price in the same box is at most $M+24$ **for all values of those two links**. Use $C_0=12$ below.

## 3. Weak conditional fields away from the marked link

Let $r_j=\beta|\Sigma_j|$ be the conditional tilt, in the [staple convention](WILSON_CRITICAL_WILSON_FLATNESS.md#2-removing-a-conditional-average-in-a-local-test). For any fixed $C_2$ we have
$$
     \sum_{i,j:\ 4\le |d_{ij}|\le C_2 L}
       |d_{ij}|^2\,\mathbb E[1_{r_j\le\sqrt\beta}a_i^2]=o(E).         \tag{3}
$$
This controls all such links together, even in the law weighted by the resampling energy.

Choose $k$ parallel to $j$ one step away transversely. Both $j$ and $k$ are noncofacial with $i$. Write $\delta=\beta^{-2/5}$ and let $G$ be the event $|\operatorname{proj}_{U_k^\perp}\Sigma_k|\le\delta$. Under conditional resampling at $k$, the probability of $G^c$ is at most $C(1+\beta)^{3/2}\exp(-c\beta\delta^2)$. Indeed on failure, with pole $m$ of the tilt, $|\Sigma_k|(1-U_k\cdot m)\ge\delta^2/(2|\Sigma_k|)\ge\delta^2/12$, and the normalization after subtracting the maximum is at least $c(1+\beta)^{-3/2}$ by a spherical cap. A zero staple sum cannot fail.

On the other hand $P_j 1_G\le C(1+\sqrt\beta)^{3/2}\delta^2=o(1)$ when $r_j\le\sqrt\beta$. The conditional density relative to Haar is bounded by the first factor up to a constant by the same cap argument. One summand of $\Sigma_k$ is an orthogonal transform of $U_j$ and the rest are fixed. Project onto **two** orthonormal coordinates of $U_k^\perp$. The Haar image is uniform in the unit disk (the squared radius is uniform by the two independent two-dimensional Gaussian lengths). A translated radius-$\delta$ disk therefore costs at most $\delta^2$.

For clarity put $J=1_{r_j\le\sqrt\beta}$, $m_{ij}=\mathbb E J a_i^2$ and $\epsilon_\beta=\sup_{r_j\le\sqrt\beta} P_j 1_G$. Splitting $a_i=P_j a_i+Q_j a_i$ on $G$, and using the corresponding split at $k$ on the complement after dropping $J$, gives
$$
 m_{ij}\le 2\epsilon_\beta m_{ij}+2\|Q_j a_i\|^2+2\|Q_k a_i\|^2+
                    C(1+\beta)^{3/2} e^{-c\beta^{1/5}}\|a_i\|^2 .
$$
Here $J$ omits coordinate $j$. Absorb the first term. The shifted distances are comparable with bounded multiplicities. The [weighted separated estimate](WILSON_CRITICAL_LINK_MOMENTS.md#1-hypotheses-and-conclusion) and the polynomial number of nearby links now prove (3).

## 4. A test varying with the radius

Use the radial function $\chi_L$ from [the fixed argument](WILSON_CRITICAL_WILSON_FLATNESS.md#3-a-spatial-identity-for-the-weighted-law), one through radius 2, zero from $2L$, linear in log radius in between. Sum over all positive plaquettes with base $y_p$, and put
$$
 f_i=\sum_p\chi_L(|x_i-y_p|) S_p,\qquad
 v_i=\sum_{p:\ i\notin p}(x_i-y_p)\chi_L(|x_i-y_p|) S_p .
$$
Clip $f_i$ to $[0,M+24]$ and project $v_i$ to the Euclidean ball of radius $2L(M+24)$. Both operations are inactive under the corresponding good price bounds. The vector omits $i$ exactly. The map $x\mapsto x\chi_L(|x|)$ is uniformly Lipschitz. On a good pair exterior $|v_i-v_j|\le C\delta_{ij}$ in the notation of [the growing test](WILSON_GROWING_MOMENT_TEST.md#1-the-estimate). For $|d_{ij}|\le L$ this uses the common box price bound and $O(1)$ for the omitted incident faces, and for larger distances it uses clipping. The exceptional event meets that test's allowance by §2.

We check $T(v)=O(E)$. Variance at $j$ is zero beyond $3L$ for large $L$. At bounded distances up to four the terms depending on $j$ have bounded coefficients and the cost summed there is $O(E)$. For $4\le |d_{ij}|\le3L$ the trivial bound $C|d_{ij}|^2$ for $\operatorname{Var}_j v_i$ suffices on $r_j\le\sqrt\beta$ by (3). Else, by the [tilted-spin estimate](WILSON_LINK_RESOLVENT_COMPARISON.md#2-sharp-tilted-spin-estimate) and $|D_j S_p|^2\le2 S_p$,
$$
        \operatorname{Var}_j v_i\le
          C |d_{ij}|^2\beta^{-1/2}\sum_{p\ni j}P_j S_p .
$$
Clipping cannot increase this variance by the two-copy formula. Pointwise
$$
         \sum_{p\ni j}P_j S_p\le C\left(\sum_{p\ni j}S_p+1/\beta\right).
$$
Indeed the current sum is $6-U_j\cdot\Sigma_j$. If $|\Sigma_j|\ge3$ use $6-|\Sigma_j|$ and the expected tilted angular loss $O(1/\beta)$, and otherwise the right side already controls a constant. Thus the cost on the large tilts is bounded by
$$
      C L^2\beta^{-1/2}\sum_i\mathbb E a_i^2
                              (S(B_{5L}(i))+L^4/\beta)=O(E)
$$
by (2). This establishes the growing-test hypotheses.

## 5. Removing the total price from the interior

By [the growing moment test (3)](WILSON_GROWING_MOMENT_TEST.md#1-the-estimate),
$\sum_{i,j\sim i}\mathbb E[(v_j-v_i)\cdot d_{ij}\,a_i a_j]=o(E)$.
For adjacent links the log cutoff gives, off the exceptional exteriors,
$$
 |v_j-v_i-d_{ij}f_i|
    \le C S(B_{4L}(i))/\log L+C S(B_5(i)).
$$
The first term is the difference of cutoffs times the displacement to the base, and the second pays for omitting incident plaquettes. Multiplying by $|a_i a_j|$ and summing costs $o(E)$ by (2) and the [fixed-neighborhood flatness estimate](WILSON_CRITICAL_WILSON_FLATNESS.md#1-a-wilson-specific-conclusion-on-large-tori), enlarging the radii by two for the $j$ terms. Exceptional exteriors cost $o(E)$ by §2. Consequently
$$
                   \sum_{i,j\sim i}|d_{ij}|^2\mathbb E f_i a_i a_j=o(E).
$$
The scalar row [identity (5)](WILSON_CRITICAL_WILSON_FLATNESS.md#3-a-spatial-identity-for-the-weighted-law) applies to this $f_i$. It is uniformly bounded and its Lipschitz constant in link $i$ stays bounded since only the six incident prices change. Thus $\sum_i\mathbb E f_i a_i^2=o(E)$. For fixed $\theta<1/4$ the cutoff through radius $\beta^\theta$ is bounded below by a positive constant for all large $\beta$, and clipping on exceptional events costs $o(E)$ for the original sum by §2. This proves (1).

For the $c_i$ law, $|c_i|^2\le P_i a_i^2$ transfers the nonincident sum directly. The six other prices are covered by [the fixed-radius transfer](WILSON_WEIGHTED_COLOR_CHARGE.md#4-applying-the-result-to-the-critical-coefficients). The conclusion also holds with the radius multiplied by any fixed constant by choosing a slightly larger exponent below $1/4$.
