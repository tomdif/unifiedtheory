# A stronger Wilson response bound from exchanging the two marked links

30 December 2026 (New York) · Proposed analytic proof for review · [Progress](WILSON_MASS_GAP_PROGRESS.md) · [Shell rotation](WILSON_SELECTED_SHELL_CHARGE.md) · [Finite and Lean checks](#6-result-and-verification)

## 1. Result on the selected law

Take the [hypotheses and notation of the shell estimate](WILSON_SELECTED_SHELL_CHARGE.md#1-result-and-inputs). In particular these are four-dimensional $SU(2)$ Wilson tori of coefficient $b=B^2\to\infty$, with $S=\exp(B^{1/100000})$, radius $R\ge S^{200000}$, periods exceeding $4R+8$ and at least $\exp((\log S)^3)$. A real gauge-invariant $|h|\le1$ has $E=\sum_i\|Q_i h\|^2>0$, where $Q_i=1-P_i$ removes the conditional mean at $i$. Require $\log(16V/E)=O(b)$ for $V$ sites, $q=R^2\|\sum_i Q_i h\|^2/E\to0$ and $2D/W\le1+o(1)$ for the zero-floor quadratic ball. Set $\Delta=q/2+2(2D/W-1)$ and use the ordered separated mixed sum $N_R$ of that estimate. For $0\le\gamma\le3/10$ we obtain
$$
   \boxed{\displaystyle
     \liminf \frac b{\log b}\big(\Delta-\gamma N_R/E\big)
                         \ge\frac{4(1-\gamma)}{5\pi^2}.}             \tag{1}
$$
This is a 20% improvement over the [previous symmetric coefficient](WILSON_SYMMETRIC_COLOR_CHARGE.md) on the common hypotheses. The large-period and large-radius assumptions matter. The argument uses the proposed analytic results linked below, including the [selected chart distance estimate](WILSON_SELECTED_CHART_DISTANCE.md).

On any subsequence where the expression before the lower limit in (1) is bounded above, for $1/2\le a<d\le661/1000$ we claim
$$
 \boxed{\displaystyle
  \liminf\frac b{E\log b}\sum_{b^a<r_{ij}<b^d}r_{ij}^2\|Q_iQ_j h\|^2
                      \ge\frac{640}{513}\frac{2(d-a)}{3\pi^2}.}       \tag{2}
$$
Here $r_{ij}$ uses link midpoints. The [cumulative bound](WILSON_SELECTED_MIXED_COST.md) dispenses with the upper rate when all distances above any fixed cutoff are included. The key here is to retain a square in the smoothing inequality. It controls how far the differentiated test is from the symmetry of a mixed conditional moment.

## 2. The retained square

Fix $a<v<d$ and $m$ large. Use the [normalized colors $c_i$, free cubes $F_i$, weights $\omega_{ij}$ and cost $P$](WILSON_SELECTED_SHELL_CHARGE.md#2-smoothing-with-the-outer-weights). In particular $\sum_i\|c_i\|^2=1$ and
$$
       P\le\frac{1+o(1)}E\sum_{b^a<r_{ij}<b^d} r_{ij}^2\|Q_jQ_i h\|^2
                             +o_m((\log b)/b)=O_m((\log b)/b).
$$
Set $\tau=9/10$, $T_j=D_j^*k_j^{-1}D_j$ for the [variable link mobility](WILSON_VARIABLE_LINK_SMOOTHING.md), and take
$$
   f_i=\tau b\left(\sum_{j\in F_i}T_j+\tau b\right)^{-1}c_i,\qquad
   G=\sum_i\sum_{j\in F_i}\omega_{ij}\mathbb E\, k_j^{-1}|D_j f_i|^2.
$$
The squared error $\sum_i\|c_i-f_i\|^2=o(1)$ follows from the unweighted estimate at $\tau=1$ by spectral calculus, since $x/(x+\tau b)\le\tau^{-1}x/(x+b)$ for $x\ge0$. We also have $\sum_i\|f_i\|^2\le1$. Expanding as in [the two weighted comparisons (2) and (3)](WILSON_VARIABLE_LINK_SMOOTHING.md#2-weighted-pairing), while keeping the square and dividing by $b$, gives
$$
 (2\tau-1-C/m-C/b)G+
   \sum_i\sum_{j\in F_i}\omega_{ij}
               \|\tau\sqrt b\,Q_j c_i-b^{-1/2} T_j f_i\|^2
                                     \le\tau^2 b P .                 \tag{3}
$$
Indeed the resolvent term contributes $2\tau bG$ before division and the Hessian loss is still $bG$. In particular $G=O_m(\log b)$. The estimates hold at fixed finite volume by elliptic approximation in the free variables.

Let $i=(x,\mu), j=(y,\nu)$ and $r=|y-x|$ use **tails**. Take $M_0=2b^a$, $M$ the largest power of two at most $b^v$, $L=\log(M/M_0)$. On the symmetric set $\mathcal I=\{M_0\le r\le M\}$ both free cubes include the opposite link and $\omega_{ij}/r^2=1+o_m(1)$ uniformly. For arrays on $\mathcal I$ define
$$
  \langle Z,K\rangle=\sum_{\mathcal I}\mathbb E\,\operatorname{tr}(Z_{ij}^{\top}K_{ij}),
  \quad \|Z\|_w^2=\langle Z,wZ\rangle,\quad w=r^2,\quad
  Z^\dagger_{ij}=Z_{ji}^{\top},\quad Z_\pm=(Z\pm Z^\dagger)/2.
$$
Exchange is an isometric involution for either $w$ or $w^{-1}$, so the two parts are orthogonal.

## 3. Which part of the gradient is constrained

Use the [conditional triples](WILSON_MOVING_COLOR_TESTS.md#1-two-identities-and-the-differentiated-tests) $\xi_j=\operatorname{Im}(U_j m_j^{-1})/\sigma_j$, where $m_j$ is the staple pole and $P_j[\xi_j\xi_j^\top]=I$. The fallback pole at zero staple sum is a fixed adjacent staple. Put
$$
 Y_{ij}=\sqrt b\,P_j[(Q_j c_i)\xi_j^\top],\qquad
 Z_{ij}=b^{-1/2}P_j[(T_j f_i)\xi_j^\top].
$$
We have $Y=Y^\dagger$ by the commuting conditional expectations on the separated pairs. Indeed $Y$ is a common scalar times $P_iP_j[h\,\xi_i\xi_j^\top]$. Conditional Bessel on the retained square in (3) bounds it below by $(1-o_m(1))\|\tau Y-Z\|_w^2$, and hence by $(1-o_m(1))\|Z_-\|_w^2$.

Conditional integration by parts gives
$$
 Z_{ij}=P_j\left[k_j^{-1}D_j f_i\,(b^{-1/2}D_j\xi_j)^\top\right].
$$
Write $U_jm_j^{-1}=t_j+z_j$ in real and imaginary parts. In left tangent coordinates $D_j\xi_j\,u=(t_j u+u\times z_j)/\sigma_j$ has operator norm at most $\sigma_j^{-1}$. At tilt $\lambda=b|\Sigma_j|$ the [sphere calculation](WILSON_LINK_RESOLVENT_COMPARISON.md#2-sharp-tilted-spin-estimate) gives $\lambda\sigma_j^2=P_j t_j$, with $P_j t_j\to1$ as $\lambda\to\infty$. On bounded tilt sets $\sigma_j$ is continuous and positive. Thus $\sigma_j^{-2}\le(6+o(1))b$ uniformly, by splitting at any fixed large tilt and then increasing it. Since $k_j\ge6$, Jensen gives $\|Z\|_w^2\le(1+o_m(1))G$. Consequently
$$
 (2\tau-1)\|Z_+\|_w^2+2\tau\|Z_-\|_w^2
                   \le(1+C/m+o_m(1))\tau^2 bP .                    \tag{4}
$$
This uses symmetry only for $Y$. The derivative array $Z$ comes from a different resolvent for each marked root.

## 4. The radial pairing

Use [the localization, frames, velocity decomposition and skew integration](WILSON_SELECTED_SHELL_CHARGE.md#3-localizing-the-field-and-the-anchor) with two parameter changes. Take $s$ dyadic comparable to $B^{.3305}$ and $e_*=B^{-.992}$. The threshold $t=B^{-1+1/128}$ times any fixed power of $\log B$ is still $o(e_*)$. With $n\le B^{1.322}$ the five per-shell errors in the force comparison have exponents at most
$$
          -.331,\quad -.001,\quad -.0005,\quad -.0005,\quad -.001 .
$$
The divergence error has exponent at most $1.322-2+.661=-.017$. The other power savings hold with the same starting radius of order $B^{1/2}$. The smoothing input used in that proof consists of the gauge identities, closeness to $c$ and $G=O_m(\log b)$, all valid for our $\tau$.

On $\mathcal I$ write $n=(y-x)/r$ for the unit vector, and use $l$ to index dyadic radii in the frame sum. Put $\mathcal R(f)e=[e,f]$ and
$$
 A^x(y)=\sum_l\theta_l(y-x) A_l^x(y),\qquad
 K_{ij}=\frac{n_\nu}{Lr}\mathcal R(f_i) A^x(y).
$$
The matrices $A_l^x$ are the [extended frame contractions](WILSON_SHELL_FRAME_EXTENSION.md#4-averaging-the-anchor-at-each-doubling) with root $x$. Use the same construction for every direction at $x$. Thus $A^x(y)$ depends on neither $\mu$ nor $\nu$, although it can depend on the entire field in the indicated cubes.

We first have
$$
                  8+o_m(1)=\langle D f,K\rangle,\qquad
                           (Df)_{ij}=D_j f_i.                         \tag{5}
$$
To see this, keep the scalar term as a pairing in [the last integration step](WILSON_SELECTED_SHELL_CHARGE.md#6-integration-and-constants). For each root it is the contraction of $D_j f_i$ against $\chi_i\mathcal R(f_i)$ times the transpose of the velocity map $e\mapsto L_j^e$ in (7) there. The bracket and error terms vanish in the summed pairing. Here are the replacements giving (5).

* On the support of the cutoff, the map $\operatorname{Ad}_{U_j} C_l^x(y+\hat\nu)^\top$ differs from $C_l^x(y)^\top$ by at most $C(t+|U_j-W_j^l|)$ by the aligned link equation. For an active shell $r\asymp l$ its counting root mean square is $O(t+\eta/l)$ over the shell, using $l\eta$ for the total chord error. The replacement of $C_l^x(y)$ by $A_l^x(y)$ then costs $O(e_*)$ in the same mean square norm. These estimates may use a whole shell for a partial shell. Since the radial difference is $O(1/(Lr))$, the resulting squared dual cost with weight $k_j/\omega_{ij}$ is $o_m(1/L)$ after summing over shells and integrating with $\chi_i^2|f_i|^2$. All bounds hold for every comparison choice, so the final measurable pairing uses only $A^x(y)$.
* The discrete radial difference agrees with $n_\nu/(Lr)$ up to $O(1/(Lr^2))$ except on two unit boundary layers, where the error is $O(1/(Lr))$. Include edges entering or exiting the annulus in this estimate, with the target kernel set to zero outside. The squared dual cost is $O_m(1/(M_0 L^2))$ by the count of sites on the layers.
* Dropping $\chi_i$ costs $o_m(1/L)$ in squared dual norm by $\sum_i\mathbb E(1-\chi_i)|f_i|^2=o(1)$, contraction and $\sum_{M_0\le |h|\le M}|h|^{-4}=2\pi^2 L+O(1)$. This last lattice sum follows by unit cell comparison as in [the annulus estimate](WILSON_SYMMETRIC_SHELLS.md#2-frequency-estimates).

Cauchy–Schwarz with $G=O_m(L)$ proves (5). The same bounds give $\|K\|_{w^{-1}}^2=O(1/L)$.

We next show
$$
                           8+o_m(1)=\sqrt6\,\langle Z,K\rangle .      \tag{6}
$$
There are two issues, the conditional mean and the derivative of the normalized triple. Write $d_j=\sum_{p\ni j}|1-U_p|$. By the shell estimate on the [mobility error](WILSON_SELECTED_SHELL_CHARGE.md#4-a-rotation-using-different-frames-at-different-distances),
$$
     \sum_{\mathcal I}r^{-4}\mathbb E\, |f_i|^2 d_j=o_m(L).           \tag{7}
$$
Indeed on $\chi_i>0$ the average over each shell of length scale $l$ is at most $C(t+\eta/l)$, and the remaining mass is $o(1)$ while $d_j\le12$. In particular the same estimate holds for $\mathbf1_{|\Sigma_j|<3}$, since $|\Sigma_j|\ge6-d_j$.

We claim $\sum_{\mathcal I}r^{-2}\|Q_j K_{ij}\|^2=o_m(1/L)$. For the product in $K$, split $f_i=Q_j f_i+P_j f_i$. By contraction the first part costs at most
$$
      \frac C{L^2}\sum_{\mathcal I}r^{-4}\|Q_j f_i\|^2
                         \le \frac{C G}{M_0^6 L^2}
$$
by the uniform conditional Poincaré inequality and $k_j\le20$. For the second part use the conditional variance of $A^x(y)$. It is bounded by a constant everywhere and by $C(\log b)^2/b$ on $|\Sigma_j|\ge3$, by the $O(\log b)$ Lipschitz bound and the strong-tilt Poincaré estimate. The event is exterior at $j$, so $|P_j f_i|^2\le P_j|f_i|^2$ followed by (7) proves the claim.

Thus in the pairing for $Z$ we can remove $P_j$ at cost $o_m(1)$ by moving it onto $K$ and using Cauchy–Schwarz. The unaveraged array has squared $w$-norm at most $(1+o_m(1))G$ by the same operator bound as in §3. Finally
$$
   B_j=k_j^{-1} b^{-1/2}D_j \xi_j
$$
is uniformly bounded and tends to $I/\sqrt6$ whenever $d_j\to0$ and $b\to\infty$. Indeed every staple is then close to $U_j$, $t_j\to1$, $z_j\to0$, $\lambda/b\to6$ and $k_j\to6$. Splitting at $d_j=\epsilon$ in (7) and then decreasing $\epsilon$ yields
$$
     \sum_{\mathcal I}r^{-2}\mathbb E\|K_{ij}(B_j-I/\sqrt6)\|_{\rm HS}^2
                                                 =o_m(1/L).
$$
Pair with $D_j f_i$ using $k_j\le20$ and $G=O_m(L)$. This proves (6) from (5). All comparisons with a minimizing field occur after differentiation.

## 5. A directional bound without a common frame

Put $H=(16\pi^2+o(1))/L$. We may choose the error in $H$ so that
$$
          \|K\|_{w^{-1}}^2\le H,\qquad \|K_+\|_{w^{-1}}^2\le 5H/8.    \tag{8}
$$
The first inequality uses $\|\mathcal R(f)\|_{\rm HS}^2=8|f|^2$, contraction, $\sum_\nu n_\nu^2=1$ and the radial sum above. For the second bound fix $x,y$ and the field. In the cross term $\langle K,w^{-1}K^\dagger\rangle$ sum over $\mu,\nu$ first. Omitting the factor $1/(L^2 r^4)$ the result is the Hilbert–Schmidt pairing of
$$
 \mathcal R\left(\sum_\mu n_\mu f_{x,\mu}\right) A^x(y)
 \quad\text{and}\quad
 -\left[\mathcal R\left(\sum_\nu n_\nu f_{y,\nu}\right) A^y(x)\right]^\top .
$$
Its absolute value is at most eight times the product of the lengths of the two sums. Bound twice that product by the sum of their squares. After summation the two terms agree by interchanging $x,y$. At each tail the angular second moment of the displacements with weight $r^{-4}$ is exactly one quarter of the total weight times $I_4$, by sign flips and coordinate permutations. The annulus fits inside every period. Hence the cross term is at most $H/4$, proving (8) by the orthogonal splitting. This bound needs no comparison between frames chosen from opposite roots.

For the deterministic estimate the fraction $5/8$ is attained. Take $A^x(y)=I$ and $f_{x,\mu}=u_\mu$ independent of $x$, with a nonzero list of four vectors. Since $\mathcal R$ is skew, the cross term per displacement before the weight is $8|\sum_\mu n_\mu u_\mu|^2$. Its angular sum is exactly one quarter of the total squared norm. This example concerns the matrix estimate alone. It does not assert the existence of such a critical Wilson reading.

## 6. Result and verification

Apply Cauchy–Schwarz to (6) in the two orthogonal spaces with the costs in (4). The dual factor satisfies
$$
 \tau^2\left(\frac{\|K_+\|_{w^{-1}}^2}{2\tau-1}
             +\frac{\|K_-\|_{w^{-1}}^2}{2\tau}\right)
 \le H\left(\frac58\frac{\tau^2}{2\tau-1}+\frac38\frac{\tau}{2}\right)
 =H\frac{513}{640}.
$$
Here the coefficient of the plus part is larger, so use its upper bound together with the total budget. For a general $\tau>1/2$, setting $z=2\tau-1$ rewrites the scalar factor as $(1+5/8+z+(5/8)/z)/4$. Its minimum occurs at $z=\sqrt{5/8}$. We took the nearby rational $z=4/5$ to keep the numerical comparison exact. Consequently
$$
            64+o_m(1)\le (1+C/m+o_m(1))\,6bP\,H\,\frac{513}{640}.
$$
Use the upper bound on $P$ and $L=(v-a)\log b+O(1)$. Take the lower limit, then $m\to\infty$ and $v\uparrow d$, which proves (2).

Add (2) for $(1/2,661/1000)$ to the [inner symmetric estimate (2)](WILSON_SYMMETRIC_COLOR_CHARGE.md#1-result-on-the-selected-law) for $(a_0,1/2)$. Omit the common endpoint. Apply the [overlap comparison](WILSON_SEPARATED_CHARGE_COST.md#4-an-explicit-correction-to-the-critical-response) on these disjoint intervals, which diverge and lie at $o(R)$, and let $a_0\downarrow0$. The coefficient multiplying $(1-\gamma)/\pi^2$ is at least
$$
       \frac13\left[2+2\left(\frac{661}{1000}-\frac12\right)
                               \frac{640}{513}\right]
                         =\frac{30802}{38475}>\frac45.
$$
A subsequence contradicting (1) would have been bounded above and hence subject to this estimate.

[Finite checks](scripts/wilson_selected_shell_checks.py) · [Recorded results](data/wilson_selected_shell_checks.json) · [Lean deductions](UnifiedTheory/Audit/WilsonSelectedShellBounds.lean) · [Axiom queries](scripts/CheckWilsonSelectedShellBounds.lean) · [Replay](scripts/check_wilson_invariant_return.py)

The calculations test conditional identities, transport signs, the angular contraction and the exponent and coefficient arithmetic. The analytic estimates, including the earlier finite chart, critical stress and inner symmetric inputs, are proposals for review. Equation (1) allows $\Delta$ to vanish. A route through [critical-mode exclusion](WILSON_CRITICAL_MODE_EXCLUSION.md) still needs a nonvanishing obstruction under its hypotheses, together with its separate physical and reconstruction inputs.
