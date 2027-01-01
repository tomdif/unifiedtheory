# A comparison that keeps the stationary action in the regular region

23 December 2026 · Research proof for review · [Dissipation and marks](WILSON_SYM27_DISSIPATION.md) · [Local classical comparison](WILSON_SYM27_CLASSICAL_LOCAL.md) · [Stationary actions](WILSON_SYM27_CLASSICAL.md) · [Masked integral](WILSON_SYM27_MASKED.md)

## 1. A one-step inequality with constants independent of the scale

The [dissipation estimate](WILSON_SYM27_DISSIPATION.md#5-the-local-inequality-with-no-regularity-hypothesis-on-the-field) pays for visits to rough regions at every step. Its comparison energy by itself has the wrong Hessian on smooth configurations. Here we interpolate **in space** between it and the stationary action. We also strengthen the test for clearing a mark. The result is an inequality suitable for insertion in a sequence of fluctuation integrals.

Use fixed finite $\alpha\ge4$. Use the normalized link and mark transition of the dissipation proof, with the adjustment in §3. Write $W(U,\Gamma,V)=\sum_l(1-\operatorname{Re} Z_l)$ using the actual pin centers, and write $i$ for the level. Then there are real actions $\mathcal B_i(U,\Gamma)$, local up to exponential tails, such that on every allowed transition,
$$
 \boxed{\begin{aligned}
 \mathcal B_0(U,\Gamma_0)&\le S_W(U),\\
 \mathcal B_i(U,\Gamma)+\alpha W(U,\Gamma,V)
 &\ge \mathcal B_{i+1}(V,\Gamma')
      +\epsilon\left(|\Gamma|+|\Gamma'|+\sum_h |X_h|^2\right).
 \end{aligned}}                                                      \tag{1}
$$
The fixed $\epsilon>0$ may be very small. The periods must exceed a sufficiently large fixed number. $X_h$ are logarithmic displacements of **the actual input** from the stationary interpolation of $V$ in a fixed one-step cell tree gauge, with the local extension defined below. They range over the independent input links left after fixing those trees. The constants do not depend on $i$ or volume. There is no error proportional to volume.

Write $A_i$ for the ordinary sym27 stationary action with the common coefficient removed. For admissible states (the invariant on all unmasked sites) we have
$$
   \mathcal B_i(U,\varnothing)=A_i(U),\qquad
   c(S_W(U)+|\Gamma|)\le\mathcal B_i(U,\Gamma)\le C(S_W(U)+|\Gamma|).
                                                                         \tag{2}
$$
There is a common $\delta>0$ such that if the maximum amplitude of $U$ is at most $\delta$, then
$$
                 \mathcal B_i(U,\Gamma)\ge A_i(U)+c|\Gamma|.            \tag{3}
$$
Thus at sufficiently regular prescribed output, summing (1) retains **the entire** stationary value and charges all rough visits as well as all deviations. The stationary history for the ordinary map attains equality with the stationary value there and carries no marks. This conclusion assumes the stationary word and weighted comparisons in the linked notes. We give the additional deductions here. The estimate is deterministic. Integrating just the lower bound on the quadratic deviations would generally lose an extensive normalization factor.

## 2. The form of the regular comparison used here

Let $E_y(U)=\sum_{p\ {\rm based\ at}\ y}e_p^2$ with $e_p=(1-\operatorname{Re} U_p)^{1/2}$. Write $K_s$ for convolution with $e^{-s\,\mathrm{dist}}$ in maximum distance. Use the price decomposition of [the local classical comparison, §2](WILSON_SYM27_CLASSICAL_LOCAL.md#2-local-prices-and-conventions), including the real extension to arbitrary fields. Uniformly in $i$,
$$
 c_0 E_y(U)\le a_i(y;U)\le C K_{s_0}E(U)(y),\qquad
               \sum_y a_i(y;U)=A_i(U)\quad\text{on regular fields}.   \tag{4}
$$
Take $a_0=E_y$. Changing links only in a set $D$ of sites and incident edges changes $a_i(y)$ by at most $C K_{s_0}\mathbf1_D(y)$, by the exponentially weighted word bound with the real clipping. Exponents may be reduced a fixed number of times. For each step choose the extended stationary interpolation $\widehat U_i(V)$ of [§3.1 there](WILSON_SYM27_CLASSICAL_LOCAL.md#31-local-completion-and-stationary-fields) with clipped face insertions outside the regular domain. Set $X_h$ by writing the tree representative of the input as $\exp(X_h)\widehat U_i(V)_h$ with $|X_h|\le\pi$ on the free links. The tree in a cell is rooted at its retained vertex, so changing input edges in a finite set changes the representative only in a fixed enlargement.

For the **ordinary** rule on a field $Y$ let $W_x$ be the sum of the pin costs based at $x$, $x$ a coarse site, and $E_x^*=\sum_{\pi y=x}E_y(Y)+W_x$. Denote the corresponding displacements by $X^Y$. Let $D'$ contain every site of $V$ where some based face amplitude is above a sufficiently small fixed threshold. For any weights $0\le\chi\le1$ put
$$
             \Omega_\chi(x)=\sum_z e^{-s\,\mathrm{dist}(x,z)}
                                                  |\chi(x)-\chi(z)|.
$$
We use the following inequality, with $\pi$ the cell projection also on the link bases:
$$
 \begin{aligned}
  \sum_x\chi(x)a_{i+1}(x;V)+c_1\sum_h\chi(\pi h)|X^Y_h|^2
  &\le\sum_y\chi(\pi y)a_i(y;Y)+\alpha\sum_x\chi(x)W_x\\
  &\quad+C\sum_x\Omega_\chi(x)E_x^*
               + C\sum_x\chi(x)K_s\mathbf1_{D'}(x).
 \end{aligned}                                                       \tag{5}
$$
In [§3.2 of the weighted proof](WILSON_SYM27_CLASSICAL_LOCAL.md#32-weighted-stability-around-this-field), retain half the positive quadratic term after the smaller errors have been absorbed. Extending the estimate from weights vanishing near $D'$ to arbitrary weights costs at most the last term in (5), since missing $X^Y_h$ are bounded. The local density identity in §3.3 there gives the other error in (5). This uses unmodified pin centers at $Y$.

There is a detail about accounting for a **single** doubling when the stationary induction uses a group of $a$ doublings. At each group boundary use the constructed word representation. At each internal phase use the same fixed-length construction from that boundary for just the prefix of length $r<a$. The finitely many prefixes preserve uniform bounds after reducing the working radii. The one-step stationary field at phase $r$ is the last input of the stationary prefix $r+1$, by stationarity and local uniqueness. To check the density transfer for that step, use the local identity [there, (6)](WILSON_SYM27_CLASSICAL_LOCAL.md#33-relating-the-two-assignments-of-the-stationary-value) twice, once for each prefix at its own output. Project the shorter prefix's site assignment one more time and subtract. The integrated prices of the common stationary history cancel, since the cell projections compose. The remaining transfers are the longer ones minus the projected shorter ones evaluated at the one-step interpolation. They satisfy the same exponential bound with a reduced exponent, by (4) there for the interpolated field, or directly by retaining the first face in its error words. Projection has bounded fibers for this fixed list. The identity is first used for regular $V$. The local folding completion in that proof gives the displayed error with $D'$ elsewhere. This argument avoids assuming that equality of two extensive actions by itself gives equality of their local densities.


## 3. The action and the change of clearing test

Choose $\kappa>\kappa_1>18$. Use the unmarked inequality (2) in [the dissipation proof](WILSON_SYM27_DISSIPATION.md#2-a-cubic-correction-for-the-unmodified-map) at a threshold $\tau$ small enough for (4)–(5), with its $h,K,c$. Keep the fixed geometry $B_0,d_0$ of §§3–4 there, and let $\Phi_y=\sum_{p\ {\rm based\ at}\ y} e_p^2(1-K e_p)$. Use the same notion of $G$ and the same notation $G^*$ for the sites outside retained input boxes. Write $Y=U^*$ for the repaired field. Thus the map actually used is the ordinary rule on $Y$ and $W_x$ of (5) is the actual pin cost by construction.

Choose a small $d>0$ with
$$
       d\le\min(1,c_0/4),\qquad  2d\kappa\le\alpha/2 .
$$
Use $\eta>0$ from §5 of the dissipation proof. We will fix a large integer $R$, a small slope $\mu>0$ and a small $\zeta>0$. In the marking rule take the isolation radius $R_0=12R$, where $R$ is much larger than $B_0$. At an isolated center $z$, clear and repair it only if
$$
                \sum_{y\in G:\,\mathrm{dist}(y,z)\le4R} E_y(U)
                          \le\zeta .                                \tag{6}
$$
This implies the old shell test. All other retention, projection, merger and birth rules remain unchanged. The dissipation estimate continues to hold. In place of the high shell price, an isolated retained center has $C_{G\cap B_{4R}(z)}\ge c\zeta^{3/2}/(R+1)^2$ by Hölder. These input regions are disjoint. The expanded testing radius is still within $R_0$. The two possible consequences of a repair that we will use are
$$
   \sum_{\mathrm{dist}(y,z)\le4R} E_y(Y)\le C_B\zeta,\qquad
   \sum_{\mathrm{dist}(y,z)\le2R} a_i(y;Y)
                 \le C_2\zeta+C_2 e^{-s_2R}.                         \tag{7}
$$
The first follows from (6) and the shell filling. The other centers are absent on the indicated neighborhood. The second follows by summing (4), using the uniform bound per site outside the radius $4R$ and absorbing polynomial factors by reducing $s_2>0$. Neither constant depends on $R,\mu,\zeta$.

Define
$$
 \rho_\Gamma(y)=\exp[-\mu(\mathrm{dist}(y,\Gamma)-R)_+],\qquad
 \theta_\Gamma=1-\rho_\Gamma ,
$$
with zero $\rho$ for the empty set. For $\lambda>0$ use the same truncated neighbor distance $l_\Gamma$ as in (7) of the dissipation proof, now with $R_0=12R$. The action is
$$
 \boxed{\displaystyle
 \mathcal B_i(U,\Gamma)
  =\sum_y \theta_\Gamma(y) a_i(y;U)
       +d\sum_{y\in G}\rho_\Gamma(y)\Phi_y(U)
       +d\sum_{z\in\Gamma}(\eta+\lambda l_\Gamma(z)).}                 \tag{8}
$$
All coefficients in this formula are positive or zero on admissible states. On unmasked sites $\Phi_y\ge E_y/2$, and on the masked sites $\theta_\Gamma=0$. Equation (4) and bounded box volume give (2). At initialization use $a_0=E$, $d\le1$ and $2\eta<\tau^2$, choosing $\lambda(R_0+1)\le\eta$. The initial mask drops the entire price at each initial center, enough for its mark cost. This proves the first line of (1). For a regular field with maximum amplitude at most $\delta$, the loss of $a_i$ is bounded by $C\delta^2\sum_y\rho_\Gamma(y)\le C_{\mu,R}\delta^2|\Gamma|$. Choose $\delta$ small after all parameters to obtain (3). At fixed parameters changing a mark far away has at most exponentially small effect on a price in (8), since the distances in $l$ are truncated and the only other distance tail is $\rho$.

## 4. Two weighted inequalities for the same step

Use the notation $\rho=\rho_{\Gamma'}$, $\chi=1-\rho$ on the output. The set $D'$ in (5) can be taken as the union of the output boxes. We need the following two estimates. Constants $s_3,C>0$ can be fixed independently of small enough $\mu$ and large $R$:
$$
 \begin{aligned}
  \sum_x\chi(x)K_s\mathbf1_{D'}(x)&\le C e^{-s_3 R}|\Gamma'|,\\
  \Omega_\chi(x)&\le C\mu\rho(x),\\
  \sum_{\mathrm{dist}(x,\Gamma')<3R/4}\Omega_\chi(x)
                          &\le C e^{-s_3 R}|\Gamma'| .
 \end{aligned}                                                       \tag{9}
$$
For the first estimate $\chi$ vanishes throughout distance $R$ and $D'$ has at most $C_B|\Gamma'|$ sites. For the second, ratios of $\rho$ at distance $u$ are at most $e^{\mu u}$, and $e^{\mu u}-1\le\mu u e^{\mu u}$. Use $\mu<s/2$. For the last use the distance $R/4$ to the support of $\chi$, then count at most $C(R+1)^4$ sites per center. With empty $\Gamma'$ all errors vanish.

A second inequality uses (2) of the dissipation proof directly by integration of superlevel sets. As there, let $A_0$ remove the boxes of the inherited centers $\Gamma^c$ and the new sites of type $P$, retaining all type $F$ sites. Put
$$
      \rho_H(x)=\max_{\mathrm{dist}(x,x')\le h+4}\rho(x').
$$
For $0<t\le1$ test the set $A_0\cap\{\rho\ge t\}$. Take the input set to be $G^*\cap\{y:\rho_H(\pi y)\ge t\}$. This contains the requisite collar by the coverage rule for retained boxes. All tested pin errors are small. Integrate in $t$, observing that the links used have base within one step of a tested site. The output loses only nonnegative prices on going to $G'$ and has $\rho=1$ at every new center. We obtain
$$
 \begin{aligned}
   \sum_{x\in G'}\rho(x)\Phi_x(V)+\tfrac{\tau^2}{2}|F|
             +c\sum_{y\in G^*}\rho_H(\pi y)\sum_{p:y}e_p(Y)^3
       \le\sum_{y\in G^*}\rho_H(\pi y)\Phi_y(Y)
                          +\kappa_1\sum_x\rho_H(x) W_x .
 \end{aligned}                                                       \tag{10}
$$
Here $p:y$ means a positive face with base $y$. Notice that the enlargement for $\rho_H$ uses only $h+4$, independent of the new isolation radius. The debit for the marks will be made separately. We have
$$
        \rho\le\rho_H\le e^{\mu(h+4)}\rho\le(1+C_h\mu)\rho\le 2\rho
$$
for small enough $\mu$, and $\rho_H=\rho$ when $\rho=1$.

Add (5) for $Y$ with weight $\chi$ and (10) multiplied by $d$. In the following comparisons, pin costs and input site costs refer to this sum, including the oscillation error $C\Omega_\chi E_x^*$. Apart from $C e^{-s_3R}|\Gamma'|$, that error can be charged at $C\mu\rho$ per unit energy on the sites with distance at least $3R/4$, by (9) and uniform boundedness per cell. For pins the coefficient is at most
$$
               \alpha(1-\rho)+2d\kappa_1\rho+C\mu\rho
                    \le \alpha-\tfrac\alpha4\rho .                    \tag{11}
$$
Choose $\mu$ sufficiently small depending on fixed constants. All pins producing type $P$ births have $\rho=1$ at their bases. By further reducing $\eta$ in advance, $\alpha\tau^2/24\ge3d\eta$. The unused part of (11) therefore covers $3d\eta$ per type $P$ birth, allowing for six assignments. The corresponding reserve for type $F$ follows from $d\tau^2/2\ge3d\eta$ in (10).


## 5. Paying for the regular action, repairs and neighboring marks

First compare to the input with only its retained centers, on the field $Y$. Use $\rho_-$ and $\theta_-$ for the weights of $\Gamma\setminus\mathcal R$. For $x=\pi y$ the projected center rule implies
$$
       \mathrm{dist}(y,\Gamma\setminus\mathcal R)
                      \ge 2\,\mathrm{dist}(x,\Gamma')-2d_0-1 .
$$
In fact each retained input center projects within $d_0$ of a selected ancestor's image, and integer-cell projection costs at most one in the reverse inequality. Hence if $\mathrm{dist}(x,\Gamma')\ge3R/4$ we have
$$
                  \rho_-(y)\le \rho(x)e^{-\mu(R/2-2d_0-1)}
                                   \le \rho(x)/2                      \tag{12}
$$
for $R$ large after $\mu$ is fixed. For $3R/4\le\mathrm{dist}(x,\Gamma')\le R$ use $\rho(x)=1$. For greater distance the exponent improves. Empty sets use the zero convention. For smaller distance $\chi(x)=0$ so $\theta_-(y)\ge\chi(x)$ still holds. If $y\notin G^*$ both regular weights vanish, and the small-price term in (10) is absent.

On $y\in G^*$ compare the sum of weighted input prices in (5), (10) to the first two terms of (8) evaluated at $Y$ with the retained centers. Before the oscillation error the difference **in favor of** the latter is exactly
$$
 [\theta_-(y)-\chi(x)]\,[a_i(y;Y)-d\Phi_y(Y)]
                   -d(\rho_H(x)-\rho(x))\Phi_y(Y).
$$
The bracket with the action is at least $3c_0 E_y(Y)/4$. At distance at least $3R/4$ use (12) and choose $\mu$ sufficiently small, independently of $R$, to absorb both the last term and the oscillation charge $C\mu\rho(x)E_y(Y)$. At smaller distance $\rho_H=\rho=1$ and only the exponentially small total error of (9) is left. This proves the comparison for the retained centers.

Next replace the two retained-center sums by the corresponding sums at $U,\Gamma$. In the $2R$ boxes about repairs bound the two retained-center terms outright by (7) and nonnegativity. Outside those boxes the difference of the $a_i$ prices due to the changed links costs at most $Ce^{-s_4 R}|\mathcal R|$ by (4) and the bounded modification size per repair. The reduction of $\theta$ in restoring the marks costs at most $C_\mu (R+1)^4 e^{-\mu R}|\mathcal R|$ there, by boundedness and summing the tails of their weights. The $\Phi$ price outside those boxes is unchanged and restoring marks can only increase its weight there. Thus the total cost of replacing the two input sums is at most $d\eta|\mathcal R|/8$ by choosing $\zeta$ sufficiently small and $R$ sufficiently large.

For completeness we allocate the mark terms with the remaining weights. Let $S$ consist of the chosen retained ancestors and $M=\Gamma\setminus S$. For each $x\in S$ with a nearest neighbor within $12R$ also chosen in $S$, the distance index decreases by at least one. If its chosen nearest neighbor is in $M$, the distance penalty may increase by at most $\lambda(12R+1)$. Each site of $M$ gets at most $(24R+1)^4$ such charges. Fix
$$
               \lambda=\frac{\eta}{8(12R+1)(24R+1)^4}.
$$
The unused marks in $M$ pay for all such increases and the repairs, with at least $3d\eta/4$ per member to spare. There is also at least $d\eta$ per new center left over from (11) and the $F$ price. Finally if $x\in S$ was isolated, its distance penalty cannot increase. In its $4R$ neighborhood the *unmasked* input has total price greater than $\zeta$ by (6), is unaltered by all repairs, and the projection of each site of this neighborhood is within $2R+1$ of the chosen image of $x$. The cubed term on the left of (10) supplies at least
$$
            c_2 d\, e^{-\mu(R+1)}\zeta^{3/2}(R+1)^{-2}
$$
for this center, by Hölder on at most $6(8R+1)^4$ faces. These neighborhoods are disjoint among isolated centers.

In sum there is a positive reserve
$$
       c_3 (R+1)^{-5} e^{-\mu(R+1)}(|\Gamma|+|\Gamma'|)
$$
with $c_3$ independent of $R$ for all sufficiently large $R$. Indeed the third-party charges were counted at most $(24R+1)^4$ times per discarded mark, the approaching pairs save $d\lambda$ per site, and $|\Gamma'|=|S|+|P|+|F|$. Take $\mu<s_3/2$ in addition to its earlier restrictions and then $R$ sufficiently large. Half the reserve covers the total $C e^{-s_3 R}|\Gamma'|$ in (9)–(11). The order of choices is the regular estimates, the dissipation constants and fixed geometry, $d,\eta$, then $\mu,\zeta$, and finally $R,\lambda$. The constants used for the distant-tail estimates do not depend on the isolation radius.

We have now proved (1) with a positive mark reserve and with the displacement term $c_1\sum_h\chi(\pi h)|X_h^Y|^2$. To remove the weight use $|X_h^Y|\le\pi$ and
$\sum_h\rho(\pi h)\le C_{\mu,R}|\Gamma'|$.
Choose a sufficiently small fraction of $c_1$ for the unweighted term and pay the lost part from the mark reserve. The change from $Y$ to $U$ affects at most $C_B|\mathcal R|$ tree coordinates, each still bounded. Reducing the fraction once more proves (1), with no loss of the positive mark reserve.


## 6. History and integral consequences

For any sequence with constant leading coefficient removed, sum (1). For maximum terminal amplitude at most the $\delta$ of (3) this gives
$$
 \begin{aligned}
 S_W(U^0)+\alpha\sum_{i<k}W_i
     &\ge A_k(V)+\epsilon'\left(
        \sum_{i\le k}|\Gamma_i|+
           \sum_{i<k}\sum_h|X_{i,h}|^2\right).
 \end{aligned}                                                       \tag{13}
$$
For $k=0$ use the regular initialization. With $\delta$ reduced, the ordinary stationary solution of [the grouped construction, §6](WILSON_SYM27_CLASSICAL.md#6-closing-the-classical-induction) has all intermediate amplitudes and all pin errors strictly below $\tau$. This follows from the uniform contraction of the finest amplitude in a full group, the bounded interpolation at all finitely many internal phases and the vanishing pin errors at zero curvature. Thus the rule never modifies it or adds any marks. It attains the stationary value and has zero displacements in (13). A competing minimizing history must have no marks and zero displacements, giving uniqueness in the tree coordinates. This argument concerns the common leading coefficient. With nonincreasing positive coefficients $b_i$ multiplying the prices at steps $i$, the intermediate comparison also retains $\sum_{i=1}^{k-1}(b_{i-1}-b_i)\mathcal B_i$. A stationary minimizer for the changed coefficients cannot be inferred without accounting for this extra term.

Here is a direct consequence for a single transition, including the power of the Haar normalizations. Fix $M$ output sites and prior marks $\Gamma$. Give the input the unnormalized bound $\exp[-b\mathcal B_i(U,\Gamma)]$ on admissible states, $b\ge1$. Use the normalized transition at $\alpha b$, and sum or integrate only histories going to specified marks $\Gamma'$ and specified $V$ (density with respect to Haar). Require optionally that $|X_h|\ge u_h$ on a specified set of free links. The incoming contribution is bounded by
$$
   \exp[-b\mathcal B_{i+1}(V,\Gamma')]
       (C b^{-135/2})^M
       \exp\left[-\tfrac{\epsilon b}2
                 \left(|\Gamma|+|\Gamma'|+\sum_h u_h^2\right)\right].   \tag{14}
$$
For this estimate the incoming integrand may be smaller pointwise, including in absolute value for a signed error. All markings and tests use the stated gauges. There are $64M$ positive fine links. Fixing $15M$ independent trees' edges (15 per cell) by internal site gauges leaves $49M$ free links with probability Haar. The gauges are at sites other than the roots, leave $V$ unchanged and have normalized integral one. Gauge covariance of the repair and the blocking rule permits this fixing. At any fixed $V$ a translation by the stationary link and integration of $\exp(-\epsilon b |X|^2/2)$ costs at most $C b^{-3/2}$ per free link by the radial density. Keep the other half for the required deviations. Each of the $4M$ output link normalizers costs at most $C_\alpha b^{3/2}$, by restriction to a cap of radius $b^{-1/2}$. The net power is $(49-4)\cdot3/2=135/2$ per output site. The indicator for the correct next marks can be bounded by one after using (1). If one sums over all unknown prior markings at once, the additional factor is at most $(1+e^{-\epsilon b/2})^{16M}$. Finite extra costs proportional to $\log(2+b)$ per mark can be absorbed for large $b$ by decreasing $\epsilon$.

The power in (14) has the appropriate number of degrees of freedom. The base $C$ in it has **not** been identified with the true fluctuation determinant. Iterating that upper estimate globally would accumulate an unacceptable error in the log integral, even after the leading logarithms cancel. Keeping the regular integral away from the marked sites, localizing the mark contributions and propagating those interactions under the next transition are needed for a quantum recursion. Also, nothing here gives a numerical crossover estimate at the moderate couplings in the block experiments.

