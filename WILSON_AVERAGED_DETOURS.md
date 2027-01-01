# Averaging three local choices at every path step

28 December 2026 · Analytic argument for review · [Deterministic path obstruction](WILSON_SINGLE_PATH_OBSTRUCTION.md) · [Ordered sum estimate](WILSON_ORDERED_FORCE_SUMS.md)

## 1. An explicit alternative and its cost

Use the [single-path theorem's assumptions](WILSON_SINGLE_PATH_OBSTRUCTION.md#1-result) on the selecting weights, tori and logarithmic profile, with $c_0\beta\le\log R\le C_0\beta$. Use the same axis at the root. For each link slot choose a shortest base path on the cover to its tail. At each step in direction $\pm\mu$ take three alternatives with equal weight. Use the original link or either of the two three-link staples around that step in two distinct transverse directions, chosen deterministically beforehand. Average the adjoint products, using independent choices at every step. This is a product of three-term matrix averages.

In a pair, either tested link may forbid some options. For each affected step replace the entire average by any deterministic option avoiding both links, allowing all six staples for this replacement. Such an option always exists, since different staples around a step have disjoint edge sets. Use consistent rules for the two orders of each pair. A fixed forbidden link affects at most a fixed number of steps since the base path is shortest. Write $T_k^{(l)}$ for the averaged rotation to the root for slot $k$, omitting both $k,l$, and $T_k^{(k)}$ for the single-slot version. Use in the [rooted correction](WILSON_ROOTED_FORCE_PAIRS.md#2-a-family-that-survives-and-has-the-same-differential)
$$
 \begin{aligned}
    M_{lk}&=\mathbf1_{\rm same\ orientation}\tfrac12(\phi_l+\phi_k)
                 g_{kl}(T_l^{(k)})^\top\operatorname{ad}_e T_k^{(l)}
                                                           &&(l\ne k),\\
    a_l&=\phi_l g_{ll}(T_l^{(l)})^\top e
                                                           &&\text{on the diagonal}.
 \end{aligned}                                                       \tag{1}
$$
Here $g_{kl}$ is the scalar Dirichlet Green kernel between tails. The pole formula is used on the diagonal. Every matrix is a contraction before the bracket, the off-diagonal coefficients are skew across the pair, and the exterior requirements are exact. This has the same differential at a pure gauge as the original formula and the same signed integration bound. This choice uses averaged color transport at each slot, with separate averaging on the two sides of the off-diagonal block.

For the actual interacting law the normalized squared residual defined in [the local force test](WILSON_LOCAL_FORCE_COMPATIBILITY.md#1-sampling-many-remote-sites) satisfies
$$
                        \boxed{\mathcal D=O(\beta\log(2+\beta)).}    \tag{2}
$$
For $r=\lfloor R^a\rfloor$, $0<a<1$, this is $o(r/\beta)$, strictly below the lower scale for the specified deterministic paths. **This bound is still much too large.** In particular it gives no improvement on the bounded cost from taking zero correction and a gauge parameter supported just at the root. The point of (2) is to show a difference between exact nonlinear realizations with the same first differential and to locate the range retained by the averaging.

## 2. Exponential attenuation on typical fields

For a base step let $U$ denote its oriented link and $V_1,V_2$ its two staple alternatives, oriented the same way. Set $F_j=\operatorname{Im}(V_j U^{-1})$. Call this step good if for every unit color $v$ at the initial vertex,
$$
          \max_j |F_j\times v|\ge s/\sqrt\beta
$$
for a sufficiently small fixed $s>0$. On this event the average of the three adjoint rotations has operator norm at most $1-c/\beta$. Indeed factor out $\operatorname{Ad}_U$ on the right. For three unit vectors the squared norm of their mean is one minus one ninth of the sum of the three squared pair differences. Here one difference has norm at least $2s/\sqrt\beta$ since $|\operatorname{Ad}_{V_j U^{-1}}v-v|=2|F_j\times v|$.

Choose steps every 12 along a shortest path of length $d$. Mark the middle link in each of their two staples. The two marked links at one step are parallel with transverse positions differing on two axes and do not share a plaquette. Across different steps the marked links have no common interaction by the separation in sum distance on a shortest path. The entire construction lies on the cover within the ball and a fixed collar. Given the other links, the marked links are independent. Each $V_j U^{-1}$ at a chosen step is an orthogonal transform of just its own marked quaternion, with tilt at most $6\beta$. The [two-face projection estimate](WILSON_GAUGE_CAPACITY_FLOOR.md#2-many-sites-obstruct-parallel-transport-in-every-color) gives conditional probability at least $3/4$ of a good step, uniformly in the exterior. For example if both cross products are small for the same direction, the shorter imaginary part lies within $2s/\sqrt\beta$ of the line of the longer, and the conditional disk bound applies in each order.

The selected indicators are conditionally independent, so except with probability $C e^{-c_1 d}$ there are at least $c_2 d$ good steps, by applying the exponential moment bound to the number of failures. Removing any bounded number for the forbidden slots preserves a positive proportion for large $d$. Consequently outside the same exceptional set for that base path,
$$
           \sup_l\|T_k^{(l)}\|\le C e^{-c_3 d/\beta}.                \tag{3}
$$
This is a norm bound on the averaged transport at the given field. It is stronger here than a bound on the expectation of a single-path rotation.

## 3. Weighted estimate without differentiating a global event

Choose a constant $A$ large. For all paths with $d\ge A\beta$ demand (3) simultaneously for the root under consideration. On the others the deterministic bound one suffices. Hence for fixed $c_4>0$ sufficiently small, with $C_A$ independent of $\beta$, the simultaneous bound is
$$
            \sup_l\|T_k^{(l)}\|\le C_A p_k,\qquad
                        p_k=e^{-c_4|x_k|/\beta}.                   \tag{4}
$$
There are at most $C(1+d)^3$ shortest-path endpoints at sum distance $d$ in the box, including orientations. Sum the single-path failure probabilities by $d$ first to obtain $C e^{-c_1 A\beta/2}$ per root. Only $4n/F=e^{O(\beta)}$ remains for selection. This latter estimate will suffice.

For the deterministic bound used on the exceptional event, $\mathcal D$ has integrand bounded by $C(1+R)^8$ since $|J_k|\le6$, each row sums at most $C R^2$ in absolute kernel size and the box contains $O(R^4)$ slots. The velocity of a single-site gauge is bounded in squared norm. We take $\log R=O(\beta)$ here, as in the physical diagonal. Thus $A$ can be fixed so the exceptional contribution is $o(1)$. In (2) and throughout this note the scale hypotheses include both $c_0\beta\le\log R$ and $\log R=O(\beta)$.

On every field separately clip each individual $T_k^{(l)}$ radially in operator norm at $C_A p_k$. These clipped matrices agree with the actual matrices on (4) and still depend only on their own path neighborhoods. **Do not** multiply the entire force sum by the indicator of (4) before applying the ordered estimate.

For row $l$ put in $I_l$ the diagonal and the slots within fixed distance, say five, of the base path to $l$. In the other terms the clipped output transport $T_l^{(k)}$ is independent of the index $k$ because only $l$ can require a detour there. Factor it out after division by $C_A p_l$, putting that deterministic scale in the input coefficients. The latter obey (2) of [the row estimate](WILSON_ORDERED_FORCE_SUMS.md#2-rows-built-using-shortest-paths) with $m=\beta$ and omit their own links as required. The exception bound there holds too. For distinct slots it uses the product $p_k p_l$. For the diagonal it only needs $C p_l|J_l|$ from the clipped pole coefficient. Equivalently one can include the diagonal separately by the singleton estimate in that proof. Applying (3) there and summing over roots gives $O(\beta\log(2+\beta))$ after dividing by $F$, using the derivative hypothesis. On (4) this estimates the full correction. Adding the single-site velocity and the exceptional bound proves (2).

## 4. A remaining issue

The local blocks at distances much larger than $\beta$ are now small, so the nonzero-rotation hypothesis of [kernel rigidity](WILSON_TRANSVERSE_KERNEL_RIGIDITY.md#2-transported-rotations-must-be-the-same-at-neighboring-sites) is lost. This explains how the construction avoids the single-path lower bound. It also means one cannot use its first differential to assume it is rotating the distant field effectively. A [lower bound for the residual](WILSON_ATTENUATED_FRAME_OBSTRUCTION.md) excludes order $1/\beta$ under the additional hypotheses there.
