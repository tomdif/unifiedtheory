# Spectral inequalities after rescaling the infinite-volume clocks

29 December 2026 · Proof for review · [Lattice comparison](WILSON_CROSS_CLOCK_SPECTRUM.md) · [Lightlike support](WILSON_SOFT_CONTINUUM_CONE.md)

## 1. Measures and assumptions

Consider a sequence of infinite-lattice probability laws satisfying the [reflection hypotheses](WILSON_CROSS_CLOCK_SPECTRUM.md#1-reflected-spaces) at each spacing $1/D$, $D\to\infty$. No fixed relation between the coupling and $D$ is needed. In particular these may be periodic Gibbs states for the isotropic $SU(2)$ Wilson specification. Take local marks $F_D$ of bounded physical support, each square integrable at its own spacing. The elementary class consists of all such sequences uniformly bounded in ordinary $L^2$. No assumption of a finite thermal partition in physical units is used.

Here is also a version for larger normalizations. Use a family of such local sequences closed under lattice reflections, signed coordinate permutations and sequences of translations bounded in physical units. For each mark and each clock in use, require a bound on the reflected squared norm **after some fixed positive physical displacement into that half-space**. More precisely, for each sequence $A_D$ in the family and each normal $c$, there is $a>0$ with
$$
              \sup_{D\text{ large}}\|\tau_{\lceil aD\rceil c} A_D\|_c
                               <\infty                              \tag{1}
$$
and the translated support on the positive side. Increasing $a$ is harmless. This larger version is conditional on (1). In the elementary class it follows from ordinary Cauchy–Schwarz.

For positive-side $F_D$ take its reflected spectral measure, restricted to finite energy, in variables
$$
     \mathcal E_c=D E_c,\qquad P(y)=D p(y)
$$
with principal angles on a basis of the wall group. Use the ordinary spatial axes for the time clock $t$ and $t-x_1$ and the remaining spatial axes for the diagonal clock $t+x_1$. Thus $\mathcal E_c$ uses the number of lattice steps per unit and has not been divided by the length of $c$. Denote the resulting measures by $\nu_{c,D}$. Use all vague subsequential limits for the family of marks, with the option of fixing one common subsequence of laws first. Write $\mathcal S_c$ for the closure of the union of the supports of the limits. The zero-energy origin may be included without affecting statements about positive energies.

The axial measures have uniformly bounded mass on compact energy intervals by (1). By [the lattice dispersion inequality (5)](WILSON_SPECTATOR_MASS.md#2-iteration-in-four-dimensions), on bounded scaled energy intervals all scaled momenta are bounded, and every axial limit satisfies
$$
                     \boxed{\displaystyle \mathcal E_t\ge |P|.}    \tag{2}
$$
Indeed $|\sin(p_i/2)|\le\sinh(E_t/2)$ implies $p_i=O(1/D)$ there. The second inequality in (5) gives (2) by the uniform Taylor estimates as $D\to\infty$. In the diagonal clock the same argument gives $|P(t-x_1)|\le\mathcal E_c$. Each spectator momentum is bounded in the same way up to a constant by first using its ordinary one-component lower bound and inserting it in the first line of [the change of clock (1)](WILSON_SPECTATOR_MASS.md#1-the-cost-of-keeping-one-momentum). In particular the only possible zero-energy point is the origin in both clocks. These bounds also give tightness after any sufficiently large fixed positive exponential tilt, by (1) with a smaller tilt for the tail. Hence all sequences have subsequential limits of the indicated kind, locally finite.

## 2. An inequality on the actual limiting supports

Use either row of the [clock table](WILSON_CROSS_CLOCK_SPECTRUM.md#2-two-choices-of-coordinates), with first clock $c$, wall direction $u$ and second clock $d$, multiplier $h$, wall direction $w$. Write
$$
               V=\mathcal E_c-iP(u),\qquad
                     X=h\mathcal E_d,\quad Y=P'(w).
$$
In the second row $P'(2x_1)=2P'_1$ in continuum variables. For every bounded function $G$ analytic on the open right half-plane and continuous at every finite point of the closed half-plane, one has
$$
 \boxed{\displaystyle  2\Re G(V)\le
     \sup_{\mathcal S_d}\{\Re G(X)+\Re G(iY)\}
                      \quad\text{on }\mathcal S_c.}               \tag{3}
$$
As usual the lower inequality follows by negation. We include the origin in both sets for the unrestricted version. Importantly (3) uses **only the limiting supports** on the right. A sequence of finite-lattice spectral points with disappearing weights could give a larger supremum in the corresponding lattice inequality.

To prove (3), fix a mark and subsequence giving a limit for clock $c$. Use [the moment formula (1)](WILSON_CROSS_CLOCK_SPECTRUM.md#2-two-choices-of-coordinates), with $K$ and $L$ growing as fixed constants times $D$. Choose them large enough that both resulting $d$-vectors have a positive physical margin in that clock and that their mixed measure has an exponentially small tail at high scaled energies uniformly in $D$. The construction is detailed below. Also take $L/D\to l_0>0$ sufficiently large for the same property of the first measure $q_c^L\nu_{c,D}$.

In fact take $K=\lceil C D\rceil$, $L=4K$, $C$ sufficiently large for the physical support and (1) for $F_D$ and $\theta_d\theta_c F_D$. The left vector of the $d$-pair is $\tau_{Kd}\theta_d\theta_c F_D$. The right vector is $\tau_{Lc-Kd}F_D$. The shift in the latter is $K d$ plus a wall shift in the first row and $3K d$ plus a wall shift in the second. Thus after reserving the displacement of (1) there are still at least $D$ extra $d$ steps for large $D$, if $C$ is large enough. The squared norm on $\mathcal E_d>R$ is bounded by a constant times $e^{-2R}$ for each vector. Both vectors are members of the allowed family. Their mixed measure in scaled variables is bounded in total variation on each Borel set by half the sum of the two positive spectral measures there, by spectral Cauchy–Schwarz and summation over partitions. This proves tightness with the claimed tails. All assertions for square-integrable marks follow by approximation at fixed spacing. In the first clock take $C$ large enough also for the analogous estimate for $q_c^L\nu_{c,D}$.

Along a further subsequence the first damped measure tends weakly to $\mu=e^{-l_0\mathcal E_c}\nu_c$ for the selected limit $\nu_c$, and the two positive and one mixed measures converge weakly as well. In particular the mixed limit $\sigma$ is supported on $\mathcal S_d$, by the domination just proved. Zero-transfer states have been killed by the extra translations.

For bounded analytic $P$ as in (3), use the disk function $P(D(1-\zeta))$ in the mixed moment identity. It is continuous on the closed disk and analytic inside, so radial approximation followed by Taylor polynomials suffices at each fixed $D$. We obtain in the limit
$$
  \int |P(V)|^2 e^{iP_\perp\cdot a}\,d\mu
   =\int P(X)\overline{P(iY)}\,e^{iP'_\perp\cdot a}\,d\sigma
                          \qquad(a\in\mathbb R^2).                \tag{4}
$$
Here the subscript $\perp$ denotes the two common spectator components. For the spectator translations use the nearest integers to $Da$. On compact sets in the scaled variables the arguments $D(1-z),D(1-q_d^h),D(1-e^{-ip'(w)})$ converge uniformly to $V,X,iY$. Boundedness and the uniform tails justify the limit. No continuity at infinity of the half-plane test is necessary.

Take $P=\exp(kG)$ at $a=0$ and let $k$ run through the positive integers. Bound the right side by the total variation times the exponential of $k$ times the supremum in (3). Take $k$-th roots on the left and use positivity. The damping is strictly positive at every finite energy. We obtain (3) on the support of every first limit, hence on their closed union. The origin, if added, satisfies the same assertion when added on the right.

## 3. Removing the zero atom and fixing spectators

The two measures in (4) give equal weight to the origin, even if their zero-energy weights have arisen through collapse at different spacings. Indeed use $P(v)=e^{-sv}$, $a=0$, and let $s\to\infty$. Then the two integrands tend to the indicators of $\mathcal E_c=0$ and $X=0$. Both of these sets consist only of their respective origins by §1. Dominated convergence gives the equality including its complex phase. Subtract these atoms in (4) before applying any support argument.

Write $\mathcal S_c^+$ for the points of $\mathcal S_c$ with positive energy. For open spectator sets $B$ one has (3) between $\mathcal S_c^+$ and $\mathcal S_d^+$ restricted to $B$. Indeed for every fixed $P$, Fourier uniqueness in (4) gives the identity also with the two spectator factors replaced by the indicator of $B$, after removal of the zero atoms. The same powers proof works with the supremum on the indicated set. Positive-energy points of the closed union in an open restriction are limits of positive-energy support points in that restriction. If the second restriction is empty the first is empty too, by $P=1$. A zero-energy accumulation point may belong to the closure of the positive set and need not carry any atom.

The [Poisson representation](WILSON_TWISTED_PLANE_MASS.md) below uses decreasing open balls in the spectator variables. It controls escape to infinite energy before conditioning on an exact spectator value. Mere equality of two infima at finite mesh would not justify this conditioning or the comparison on the limiting supports.

