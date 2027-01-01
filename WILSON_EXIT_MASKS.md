# What the strong reference can see at the last block

23 December 2026 · [Gemini's Wave 17 proposal, §2.2](mass_gap_swarm_20261221/route_a_pressure/WAVE17_ALL_DEPTH_SJ_EXIT_AND_INTEGRAL_BRIDGE.md) · [One-link replay](scripts/wilson_exit_masks.py) · [Enclosures](data/wilson_exit_masks.json) · [The fixed-depth integral](WILSON_SYM27_INTEGRAL.md)

**Finding.** The separate final-field truncations in (MS-2) of Wave 17 cannot meet its numerical examples with a small-curvature cutoff. This leaves its conditional implication and the general aspect-ratio inversion intact. Below are two replacements for the truncation. The second requires estimates only on integrals with some output links set equal to the identity. The necessary decay estimate on the actual Wilson trajectory is open.

## 1. A triangular set of faces

Let the $d$ periods be at least two, $M$ their product, $G=SU(2)$ with chord $|U-1|=\sqrt{2-2\tau(U)}$, $\tau=\operatorname{Tr}/2$. Write $\mathcal S_\delta=\{\max_p |U_p-1|\le\delta\}$. Suppose a measure has a conditional probability at most $p<1$ for any given link to fall in any chord cap of radius $\delta$, given all other links. Then
$$
  \boxed{\quad \nu(\mathcal S_\delta)\le p^{(d-1)(M-1)} .\quad}          \tag{1}
$$
In fact there are $k=(d-1)(M-1)$ different faces $P_i$ such that for every subset $A$,
$$
  \nu\big(|U_{P_i}-1|\le\delta,\ i\in A\big)\le p^{|A|}.
$$
The remaining $M+d-1$ links in the construction consist of a tree and one seam link per axis. No gauge fixing of the measure is used.

To see this, start with the non-wrapping time links of every temporal column and one time seam link at spatial origin. At time zero use the same construction recursively in $d-1$ dimensions, with all links in one dimension used as seeds. Once the slice is filled, reveal spatial links one slice after another using temporal faces. Each new link closes a square whose other three sides are known. Finally reveal the remaining time seam links in the order of a spatial spanning tree from the origin, using the two spatial links at times zero and last, and the already revealed parent seam link. This uses $M+d-1$ seeds by induction. There is one new square per other link. A face constraint on its new link is exactly a cap, by bi-invariance and inversion. Condition on all links except the **last** selected new link, remove its event and repeat backwards. The earlier events do not involve that link. Under independent probability Haar the events for these faces are independent and the subset bound is exact with the Haar cap probability.

## 2. Conditional cap probability

If the link density in unit quaternions is proportional to $\exp(h\cdot u)$ with $|h|\le H$, use
$$
 p_H(\delta)=
 \frac{(2/\pi)\int_0^\theta e^{H\cos r}\sin^2r\,dr}
      {2I_1(H)/H},\qquad \theta=\arccos(1-\delta^2/2).                    \tag{2}
$$
At zero the denominator is one. For fixed concentration a cap centered at the maximum of the density maximizes the integral. This follows by subtracting the boundary density on the difference of the two caps. The centered probability increases with the concentration by positive covariance of two increasing functions of $\tau$. If the conditional log density includes another function of oscillation at most $\Delta$, replace $p$ by $p/(p+e^{-\Delta}(1-p))$ by comparing odds.

For Wilson with coefficient $c$ in front of $\tau$, take $H=6|c|$. For plaquettes and unoriented planar $1\times2$ rectangles on periods at least five, take $H=6|b_{\rm plq}|+18|b_{\rm rect}|$ by counting appearances. Each term is linear in a link or its quaternion conjugate. A different application is the final output law under normalized polar pins of strength $h_*$ on every link. Conditional on the entire input each output is a tilted Haar variable with $H=h_*$. The same bound survives mixing over the input conditioned on the other outputs. A fixed $h_*$ gives exponential suppression of the all-small set even there. No such uniform assertion follows if $h_*$ grows without bound.

In Wave 17 (17.11), the full-period reference contributes
$$
 \log(1+\epsilon_{\rm lf}^{\rm ref})
 \ \ge\ -\log\nu_N(\mathcal S_\delta)
 \ \ge\ -3(N^4-1)\log p_H(\delta).                                     \tag{3}
$$
The first inequality uses the very definition in (MS-2). The following are rigorous **lower** bounds on (3), rounded down. The last column is a necessary lower bound on $\delta$ to meet the listed reference odds, using only (3).

| Reference and $(N,t)$ | $\delta=0.1$ | $\delta=1$ | $\delta=1.99$ | Target odds | Necessary $\delta>$ |
|---|---:|---:|---:|---:|---:|
| Wilson through $0.820$, $(80,16)$ | 709227289 | 20483107 | 174 | 0.0819 | 1.999939119196 |
| Wilson through $0.820$, $(160,20)$ | 11347636892 | 327729721 | 2793 | 0.1355 | 1.999986803579 |
| $|b_{\rm plq}|\le0.12,\ |b_{\rm rect}|\le0.03$, $(400,54)$ | 567918159242 | 70825246606 | 30774948 | 0.1519 | 1.999999972202 |

Even assigning the entire $h_v(6.785/v)$ to this term in the two Wilson cases, with zero reference cost and zero other errors, would need $\delta>1.999637773522$ and $1.999895076262$, respectively. The Wilson reference cost is nonnegative by positive transfer. For a reference with no positivity one must include its signed cost or its certified upper bound. The obstruction applies to the stated truncation test. It has no implication against a mass gap.

For reproducibility, the script uses $J_n=\int_0^\theta \cos^n r\,dr$, $J_0=\theta$, $J_1=\sin\theta$ and
$$
 (n+2)J_{n+2}=\sin\theta\cos^{n+1}\theta+(n+1)J_n .
$$
Sum $(2/\pi)H^n(J_n-J_{n+2})/n!$ through $128$, adding the interval error $e^{|H|}|H|^{129}/129!$ before normalization. The complementary cap at opposite tilt is checked separately. Arb at 160 and 256 bits gave the same record. The script also verifies the pivot order on six sample tori.

## 3. Keeping the full measure

Let $q=t,N$, $v=N/t$, $M_q=N^3 q$. Let $I_q$ denote the exact positive final density, including any consistent normalization per site. Use any strictly positive reference weight $w_q$, normalized law $\nu_q$, and a common constant $d$. Put
$$
 r_q(V)=\log[I_q(V)/w_q(V)]-d M_q,\qquad F_q=\log \mathbb E_{\nu_q} e^{r_q}.
$$
The error in $\mathcal H_v$ is exactly $v F_t-F_N$. For any partition into masks $D$, with reference probabilities $a_q(D)$, it suffices to show
$$
 \begin{aligned}
 \log\mathbb E_{\nu_t}[e^{r_t}\mid D]&\le u(D),&
 \log\mathbb E_{\nu_N}[e^{r_N}\mid D]&\ge l(D),\\
 v\log\sum_D a_t(D)e^{u(D)}
        -\log\sum_D a_N(D)e^{l(D)}
        &\le h_v(6.785/v)-\mathcal H_v^{\rm ref}.
 \end{aligned}                                                       \tag{4}
$$
This follows by total expectation, omitting null masks. Large-field masks may carry almost the entire measure. Knowledge of $r_q$ only on $\mathcal S_\delta$ cannot imply (4) in general. For example multiplying the short density outside this set by an arbitrary large factor leaves every interior estimate unchanged.

One concrete version uses $X_i$ equal to the indicator of the cap on triangular face $i$. If $r_t\le u+\sum_i c_i X_i$ and $r_N\ge -l-\sum_i d_i X_i$ with $c_i,d_i\ge0$, then
$$
 vF_t-F_N\le v u+l+v\sum_i\log(1+p(e^{c_i}-1))+p\sum_i d_i.            \tag{5}
$$
Expand the product on the short torus and use (1) for each monomial. Apply Jensen on the long torus. These costs are for exceptions supported on **smooth** pivots in an already controlled rough background. For example $p\le3.164\cdot10^{-9}$ at $\delta=0.001$ and $H=4.92$. This illustrates why a correct estimate in the opposite direction, extending the action to rough inputs, is essential. A local expansion at a fixed $V$ also needs further justification to give cancellation after integration against different $\nu_q$.

## 4. An interpolation with no reference law

Normalize the last pin by $w(h)=2I_1(h)/h$, so the output link density given the input is $k_h(V B^{-1})=e^{h\tau(V B^{-1})}/w(h)$. Write $G_q(A)$ for the integral with just the output links in $A$ fixed to the identity, integrating all other links over their entire group. In particular $G_q(E)=I_q(1)$ in this normalization and $G_q(\varnothing)=Z^{\rm fine}_q$ up to a constant per site. These are ordinary positive integrals over the pre-output fields with factors $k_h(B_e)$ for $e\in A$.

For a link $e$ take $A$ to be independent Bernoulli-$s$ on the other edges, and put
$$
 L_q(s)=(4M_q)^{-1}\sum_e \mathbb E_s
             \log\frac{G_q(A\cup\{e\})}{G_q(A)} .
$$
Then
$$
 \boxed{\displaystyle
 \mathcal H_v^{\rm fine}
  = v\log I_t(1)-\log I_N(1)-4N^4\int_0^1[L_t(s)-L_N(s)]\,ds .}          \tag{6}
$$
Differentiate the expectation of $\log G_q$ in the independent inclusion probabilities and integrate from zero to one. This is a finite polynomial identity. The first difference involves **only flat output**, where the earlier [integral expansion](WILSON_SYM27_INTEGRAL.md) applies at fixed depth. The second uses no restriction on the curvature of the free outputs. In particular a bound on the integral of the signed difference would suffice. Approximating each insertion separately to a fixed absolute error per link would be costly.

Each insertion is the log of the expectation of a single $k_h(B_e)$ in the partially tilted measure. It vanishes exactly when the endpoints of $e$ are disconnected in $A$. A common gauge rotation on one component leaves all existing half traces unchanged and makes $B_e$ Haar after averaging. In general the log is between $-h-\log w(h)$ and $h-\log w(h)$. For $N\ge t\ge4$, $0\le s<1/7$, and $a=6+\mathbf1_{t=4}$,
$$
 |L_t(s)-L_N(s)|\le 2h
 \left(a s^3+\frac{7^{l-1}s^l}{1-7s}\right),\qquad
 l=\begin{cases}5&t\ge6,\\4&t<6.\end{cases}                           \tag{7}
$$
There are six three-edge detours around a unit face and at most one extra three-edge winding path. A path of length four between the endpoints is impossible if all periods are at least six. Count longer simple paths by at most seven choices per step, the last step forced. Each is present with probability $s^{\rm length}$. The same upper probability bound multiplies both endpoints of the log interval, which contains zero. This proves (7).

One may instead stop deletion at a deterministic set of edges. The [sparse grid calculation](WILSON_CLAMPED_GRID.md) gives choices where removing **all** the remaining constraints takes a controlled fraction of the pressure budget, with no small-curvature estimate on any of the liberated links.

