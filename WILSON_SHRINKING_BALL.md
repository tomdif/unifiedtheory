# A shrinking Wilson ball and a fixed physical generator

30 December 2026 (New York) · Proposed argument for review · [Progress](WILSON_MASS_GAP_PROGRESS.md) · [Inner mixed cost](WILSON_TILED_MIXED_COST.md) · [Earlier fixed radius test](WILSON_MIXED_LINK_CRITERION.md)

## 1. A bound before any local hypothesis

The [larger-shell argument](WILSON_TILED_MIXED_COST.md#1-statement-and-assumptions) gives a correction of order $\ell=(\log b)/b$. At fixed physical radius that correction goes to zero. Here the ball has physical radius $c\sqrt\ell$ and **only the ball shrinks**. The stochastic generator, the patch used to remove a stationary contribution and the wave speed stay in fixed physical units.

Use the ordinary four-dimensional isotropic $SU(2)$ Wilson tori at bare half-trace coefficient $b\to\infty$. Let $d$ denote ticks per physical unit. Fix a large physical period $P$ during refinement, with $n=(Pd)^4$ sites. Write $Q_i$ for the one-link conditional residual and $H=\sum_i Q_i$. Set
$$
 \begin{gathered}
   L=d^2 H,\quad e=\langle h,Lh\rangle,\quad u=\|Lh\|^2,\qquad
   R=\lfloor c d\sqrt{\ell}\rfloor,\quad c>0,\qquad
   I=\pi^2/6,\qquad A_*=\frac{14}{15\pi^2}.
 \end{gathered}
$$
Take $\log d=O(b)$ and the lower size assumptions of the larger-shell argument at this $R$, including $R\ge\exp(200000 b^{1/200000})$ and $Pd\ge\exp(b^{3/200000})$. These hold eventually for $\log d\asymp b$. In particular $1/R=o(\ell)$, $b^{.821}=o(R)$ and $Pd>4R+8$ eventually. Retain the analytic inputs of that argument throughout. They are research estimates subject to review.

For $p(x)=(1-|x|^2)_+$ use the endpoint averages $p_{zi}$ at scale $R$ and center $z$. Define
$$
 \begin{gathered}
   A_z=R^2\sum_i p_{zi} Q_i,\qquad
   w_z=\langle h,A_z h\rangle,\quad X_z=\|A_z h\|^2,\quad
   D_z=\langle h,A_z(1+A_z)^{-1}h\rangle ,\\
   Y_z=X_z-3w_z+4D_z\ge0,\quad
   S=\sum_x p(x/R),\quad W=\sum_z w_z=SR^2e/d^2 .
 \end{gathered}
$$
The sign follows from $x^2-3x+4x/(1+x)=x(x-1)^2/(1+x)$. Write $X,D,Y$ for sums over all centers.

For real gauge-invariant $|h|\le1$ with $u$ bounded, the first consequence is
$$
 \boxed{\displaystyle
     4D-2W\ \ge\ I c^6 d^4\ell^4
               \left(A_* e-\frac{c^2}{2}u-o(1)\right).}             \tag{1}
$$
The error is uniform at each fixed $P$ and fixed upper bound on $u$. In particular the conclusion is about every such reading, with **no assumption on $D$ or positive lower bound on $e$**. Section 2 proves a stronger version including additional nonnegative terms on the right.

Here is the simplest use of (1). Let $F_z$ be the links touching the open cube of fixed physical side four about $z$, including links to its boundary. Write $V_z(h)$ for the mean conditional variance given all links outside $F_z$. With $\alpha>0$ and $0\le\sigma<A_*$ fixed, an **open** input would be
$$
   4D+4\alpha\ell^4\sum_z V_z
           \le (2+\sigma\ell)W+o_P(d^4\ell^4).                      \tag{2}
$$
Only bounded invariant readings with bounded $u$ are required. The subscript $P$ allows dependence on the fixed period. Section 3 gives a sufficient local test, including relaxations of (2). Under (2) and the separate repair, transfer and reconstruction assumptions of §4, the proposed selected mass bound is
$$
          m_{\rm selected}\ \ge\ \frac1c
                         \sqrt{\frac43(A_*-\sigma)} .
$$
For $c=1,\sigma=0$ this is $\sqrt{56/45}/\pi$. This number illustrates the implication. There is no proof here of (2) for that choice, or for any choice. No uniformity as $c$ decreases is presumed.

## 2. Keeping nearly all of the other costs

Use the [exact overlap coefficients](WILSON_PATCH_PROFILE_BOUND.md#2-summing-the-translated-forms). For the site autocorrelation $G(v)=\sum_x p(x/R)p((x-v)/R)$ set
$$
 d_0=(G(0)+G(e_1))/2,\quad o_0=(G(e_1)+G(e_1+e_2))/2,\quad
 a_0=(d_0+o_0)/2,\qquad \tau=(d_0-o_0)/(2o_0).
$$
Write $A_{z,\mu}$ for the part of $A_z$ in link direction $\mu$, and $T_z=\tau\sum_\mu\|A_{z,\mu}h\|^2$, $T=\sum_z T_z$. For ordered pairs excluding equal, cofacial and consecutive collinear links put
$$
   a_{ij}=a_0-(1+\tau{\bf1}_{\mu_i=\mu_j})\sum_z p_{zi}p_{zj},\qquad
   J_{\mathcal B}=R^4\sum_{(i,j)\in\mathcal B}
                                 a_{ij}\|Q_iQ_jh\|^2 .
$$
Use $J_<$ for pairs with midpoint distance $r_{ij}<b^{.821}$ and $J_>$ for the rest, including equality. All these coefficients are nonnegative at sufficiently large $R$ by the [explicit overlap loss](WILSON_MIXED_LINK_CRITERION.md#2-an-explicit-constant-for-the-overlap-loss).

For any fixed $0\le\gamma<1$ and any $0<\theta\le1$ with $\ell/\theta\to0$, set $A_\gamma=(1-\gamma)A_*$. Then
$$
 \boxed{\displaystyle
 4D-2W-(1-\theta)(Y+T+J_>)-\gamma J_<
       \ \ge\ I c^6 d^4\ell^4
                \left(A_\gamma e-\frac{c^2}2 u-o(1)\right).}         \tag{3}
$$
In particular $\theta=\sqrt\ell$ is allowed. Here $\gamma$ multiplies the **exact** inner overlap cost. It has a different normalization from a coefficient on the whole-distance cost with weight $\min(r^2,R^2)$. Taking $\theta=1,\gamma=0$ recovers (1).

**Proof.** Put $B_d=I c^6 d^4\ell^4$. Matching the two types of noncommuting pairs gives
$$
 X+T+J_<+J_>
    =R^4 a_0\|Hh\|^2 + R^4(1+\tau)(d_0-o_0)e/d^2
                          +O(W/R)
    =W+B_d\left(\frac{c^2}2 u+o(1)\right).                          \tag{4}
$$
To see the first equality expand the squares. The diagonal has coefficient $(1+\tau)d_0$, both types of cofacial pairs have coefficient $a_0$, and every included commuting pair has coefficient $a_0$ after restoring its loss. The two consecutive collinear neighbors have coefficient $a_0+O(R)$ before restoring $R^4$, by the [fixed-offset translation estimate](WILSON_SEPARATED_CHARGE_COST.md#4-an-explicit-correction-to-the-critical-response). Bounded degree gives the error shown. The same estimates give
$$
 S=IR^4+O(R^3),\qquad a_0=IR^4/2+O(R^3),\qquad
 (1+\tau)(d_0-o_0)=IR^2+O(R).
$$
Use $R/(d\sqrt\ell)\to c$, $e^2\le u$ and $1/R=o(\ell)$. In particular $\ell W/B_d=e+o(1)$. The second term on the last side of (4) comes from $R^8 u/d^4$, with the same power of $\ell$ as $\ell W$. No ratio involving $1/e$ was used.

By (4) and the definition of $Y$, the left side of (3) equals
$$
       (1-\gamma)J_<+\theta(Y+T+J_>)
                           - B_d\left(\frac{c^2}2 u+o(1)\right).    \tag{5}
$$
Take a subsequence on which $e$ converges. If it tends to zero, nonnegativity proves (3), including readings of zero energy. Otherwise it suffices to consider subsequences with the first two terms of (5) bounded by $O(B_d)$. On them
$$
 J_</W=O(\ell),\qquad (Y+T+J_>)/W=O(\ell/\theta)=o(1).
$$
Equation (4) now implies $X/W\to1$. Hence $2D/W\to1$. Also $q=(R/d)^2 u/e\to0$, $E=e/d^2>0$ and $\log(16n/E)=O(b)$. Thus the [cumulative mixed bound (2)](WILSON_TILED_MIXED_COST.md#1-statement-and-assumptions) applies without imposing an upper rate on $2D/W-1$.

For fixed $K\ge2$ and $K\le r_{ij}<b^{.821}$ the same translation estimate gives
$$
       \frac{R^2 a_{ij}}S
              \ge (1-O(K^{-2})-o(1))r_{ij}^2 .
$$
Indeed the endpoint offsets have mean squared displacement $r_{ij}^2+1/2$, the matching corrections cost $O(R^2)$ in $a_{ij}$ and $b^{.821}=o(R)$. Since $W=SR^2 E$, divide $J_<$ by $\ell W$, apply the cumulative lower bound on this interval, then send $K\to\infty$. This gives $\liminf J_</(\ell W)\ge A_*$. Substitution in (5) proves (3). The subsequence argument gives the stated uniformity by applying it to any sequence violating the bound by a fixed amount on the displayed scale.

## 3. A sufficient test with equal mean link energies

Use a fixed reference torus of side $r\ge64$ divisible by 16 with the same coefficient as the ambient period at that depth. Take $F=F_0$ from §1 and $Z$ the remaining links on plaquettes meeting $F$. All active links of the ball lie in $F$ eventually. On the patch use its actual conditional Wilson measure given $Z$, then integrate over the reference collar. Use a passive independent seed, held fixed in every conditional operation. Bars take the additional mean over this seed. For each seed a real reading $g(F,Z)$ is invariant at the interior vertices. Restrict to
$$
    |g|\le w(Z),\qquad
    \mathbb E_{\rm ref} w^{21/10}\le1,\qquad
    d^6\overline{\|Q_i g\|^2}=\xi\quad(i\in F),\quad 0\le\xi\le1 .    \tag{6}
$$
The envelope $w\ge0$ may vary with the reading and mesh. Only **one** value of $\xi$ is used across the links of any mixture. We can further restrict to mixtures for which the Gram entries $\overline{\langle Q_i g,Q_j g\rangle}$ coincide for all pairs related by translation and signed permutation within the patch. Here one needs only that the two pairs lie in $F$. No condition on the intermediate translates is intended.

In the patch evaluate $w_0,X_0,Y_0,T_0,D_0,V_0$ on $g$ in place of $h$ as before. The envelope $w(Z)$ is distinct from the energy $w_0$. For either distance class use the local statistic
$$
       j_{\mathcal B,0}=R^2
         \sum_{(i,j)\in\mathcal B\cap(F\times F)}
             p_{0i}\,\frac{R^2a_{ij}}S\,\|Q_iQ_jg\|^2 .
$$
The geometric coefficients on this fixed patch are identical on the reference and ambient tori. The site autocorrelation is supported within $2R$, and all relevant displacements inside $F$ have unambiguous representatives on both tori. The squared term is a quarter of a [four-reading mixed difference](WILSON_BALL_MIXED_DIFFERENCES.md#3-what-the-cost-measures).

For one choice of $c,\theta,\gamma$ as above, $\alpha>0$ and $0\le\sigma<A_\gamma$, the following **unproved** local estimate suffices, at each sufficiently large fixed ambient period,
$$
 \boxed{\displaystyle
  \sup_{(6)}
   \left\{
    (1-\sigma\ell)\bar w_0+\theta\bar Y_0+4\alpha\ell^4\bar V_0
     -\bar X_0-(1-\theta)(\bar T_0+\bar j_{>,0})-\gamma\bar j_{<,0}
   \right\}=o_P(\ell^4).}                                            \tag{7}
$$
The supremum can use the extra Gram restriction above. When $\theta=1,\gamma=0$, (7) asks just for $4\bar D_0+4\alpha\ell^4\bar V_0\le (2+\sigma\ell)\bar w_0+o_P(\ell^4)$. The equal energies give $\bar w_0=4SR^2\xi/d^6$. For $\theta=\sqrt\ell$ the lower bound requested of $\bar X_0$ allows nearly all the directional and outer mixed costs as credits. The constant in the conclusion then stays the same for $\gamma=0$.

**Direct ambient version.** One can instead impose (7) under the ambient marginal of $(F,Z)$ with $w=1$. The rest of the test is unchanged. This alternative needs no comparison of collar probabilities for this step.

**Justification of the restriction and transfer.** Take any bounded invariant ambient $h$ as in §1. Use a uniform random translate and signed coordinate permutation, with inversion on reversed links. Given $Z$, sample the additional exterior with a passive seed from its ambient conditional law. This is possible independently of $F$ given $Z$ by Wilson locality. The same seed is used for all local comparisons of the reading. Invariance at the interior vertices survives because no outside link is incident to these vertices. Every patch link now has mean energy $e/(4nd^2)$, and all Gram entries have the stated symmetries by the uniform group average.

For the reference version let $\Lambda$ be the ambient collar density relative to the reference collar. Multiply that random patch reading by $\sqrt{\Lambda(Z)}$. All quadratic quantities in (7) and the Gram entries are exactly preserved after changing marginal. Each conditional operation fixes $Z$, including the ball resolvent by its conditional semigroup representation. The patch conditional laws agree. This argument changes the reading by the square root of the likelihood and does not apply a power loss to the error in (7).

For this step use the [block comparison](WILSON_LOCAL_RECTANGLE_COPIES.md#1-the-inequality) with bounded reference excess, as in the [reference assumptions](WILSON_REFERENCE_PATCH_GAP.md#1-one-choice-of-parameters). For any collar event $B$ it gives $\rho(B)\le C\,\nu(B)^{1/16}$ for ambient and reference probabilities $\rho,\nu$. Applied to $B=\{\Lambda>t\}$, this gives $t\,\rho(B)^{15}\le C^{16}$ when $\rho(B)>0$, since $\nu(B)\le\rho(B)/t$. Hence
$$
      \mathbb E_\nu(\sqrt\Lambda)^{21/10}
                  =\mathbb E_\rho\Lambda^{1/20}\le C'
$$
by integration of the tail, since $1/20<1/15$. Divide the reading by a fixed constant to meet both caps in (6). Indeed $d^6 e/(4nd^2)=e/(4P^4)$ is bounded. The constant can depend on $P$ and the bound on $u$, which preserves the order of the error. For the direct ambient version only the energy cap may require rescaling.

Undo the rescaling and multiply by $n$. The average of each single-center term now gives its sum over the ambient torus. For a pair the sum of $p_{zi}$ over centers for which both links are in $F_z$ is at most $S$. Hence $\sum_z j_{\mathcal B,z}\le J_{\mathcal B}$. Increasing these nonnegative credits leaves
$$
      4D-2W-(1-\theta)(Y+T+J_>)-\gamma J_<
         +4\alpha\ell^4\sum_z V_z
                     \le \sigma\ell W+o_P(d^4\ell^4).                \tag{8}
$$
This proves the required transfer. No sample average over a finite list of probes verifies (7).

## 4. From the local test to physical units

Under (7), put
$$
    \lambda=\frac{2(A_\gamma-\sigma)}{c^2}>0,\qquad
    \kappa=\frac{8\alpha}{I c^8}>0 .
$$
We obtain, uniformly for real $|h|\le1$ at each sufficiently large fixed $P$,
$$
     \boxed{\displaystyle
       \|Lh\|^2\ \ge\ \lambda\langle h,Lh\rangle
                       +\kappa d^{-4}\sum_z V_z(h)-o_P(1).}         \tag{9}
$$
For invariant $h$ with bounded $u$ combine (3) and (8), using $\ell W/B_d=e+o(1)$. This also explains why the power four of $\ell$ in (7) matters. In particular the argument retains the variance term when $e\to0$.

To remove invariance for bounded $u$, write $h=h_0+h_\perp$ using the orthogonal projection onto gauge invariants. Then $|h_0|\le1$. The projection commutes with $L$ and with omission of $F_z$ since every gauge change maps the exterior sigma algebra to itself. Thus all three forms in (9) split orthogonally. The [star inequality](WILSON_LINK_RESOLVENT_COMPARISON.md#5-removing-gauge-charges-from-the-physical-test) gives $L\ge d^2/(1+16b)$ on the discarded subspace. This lower bound diverges, so its squared generator controls $\lambda$ times its energy, and $\|h_\perp\|^2\le (1+16b)e/d^2=o(1)$. Its total normalized variance costs at most $P^4\|h_\perp\|^2$. Finally a violation of (9) by a fixed amount implies $u\le\lambda e+\kappa P^4$, hence $u\le\lambda^2+2\kappa P^4$ by $e^2\le u$. This proves the uniform statement.

Keep inputs 1–3 of [the reference argument](WILSON_REFERENCE_PATCH_GAP.md#1-one-choice-of-parameters) with reference side as in the [link version](WILSON_REFERENCE_LINK_GAP.md#1-the-local-test), including one-center repair, the sign estimate, the ordered limits and all separate selected-field assumptions. The following details track both time scales.

* For real $|f|\le1$ of fixed positive-time local support take $F'=(f-\tau_2 f)/2$. Apply (9) to $e^{-tL}F'$ for each fixed $t>0$, dropping the variance. The heat preserves the sup bound. In every ordered limiting diagonal spectral measure of $L$ this gives $\int x(x-\lambda)e^{-2tx}\,d\rho(x)\ge0$. Any positive weight strictly between zero and $\lambda$ gives positive weight on some compact subinterval there. At large time its negative contribution dominates the tail at and above $\lambda$. Thus the open interval is excluded.
* For $G_t=(1+tL)^{-1}F'$ the sup bound also holds and $\|LG_t\|\le1/t$. By (9), $d^{-4}\sum_z V_z(G_t)\le(\kappa t^2)^{-1}+o_P(1)$. Every cube of maximum radius $.92$ has its outgoing links covered by at least $c_0d^4$ of the fixed side-four patches, with $c_0>0$ independent of the mesh and period. The error of omitting that cube is at most the average of their variances. It vanishes uniformly over centers in the ordered limits ending with $t\to\infty$. Apply [one-center repair and the exterior sign estimate](WILSON_REFERENCE_PATCH_GAP.md#3-from-a-missing-unit-cube-to-any-fixed-missing-cube) as in [the zero atom proof](WILSON_REFERENCE_LINK_GAP.md#3-removing-an-atom-without-assuming-stochastic-memory-loss). This removes the atom at zero on $F'$.
* The [wave bound](WILSON_LINK_WAVE_CONE.md#1-a-limiting-matrix-element) uses $L=d^2H$ with speed parameter $a=1$. The [physical transfer proof](WILSON_REFERENCE_LINK_GAP.md#4-physical-decay) gives $|\langle\Theta F',\tau_k F'\rangle|\le 2e^{-k\sqrt{2\lambda/3}}$ in ordered upper limit, for each fixed integer $k>0$. In the reflected measure of $f$ the multiplier is $x^k(1-x^2)^2/4$ for $x=e^{-\Delta E}$. The estimate excludes every compact band of strictly positive physical energies below $\sqrt{2\lambda/3}$ by sending $k$ to infinity. The [selected-field passage](WILSON_LOCAL_TO_SELECTED.md#1-statement) therefore gives
$$
      \boxed{\displaystyle
        m_{\rm selected}\ge\sqrt{2\lambda/3}
              =\frac1c\sqrt{\frac43(A_\gamma-\sigma)}.}            \tag{10}
$$

An alternative is to use $\alpha=0$ with the separate [qualitative variance input (7)](WILSON_BALL_RESPONSE_CRITERION.md#5-a-version-with-no-update-floor) at fixed physical radius two. The fixed patch generator there is bounded above by $4L$ as a quadratic form. That input and repair then handle zero as in that proof. The open interval and (10) are unchanged.

## 5. What remains to be proved

**Follow-up.** The [network argument](WILSON_NETWORK_COMPRESSION.md#3-keeping-the-full-ball) projects the input on the left of the simple test off long paths and certain separated networks with $o(\ell^4)$ error, under the additional size and separation conditions there. It leaves the right-hand energy on the original reading. Neither that step nor the [compressed resolvent formulation](WILSON_NETWORK_COMPRESSION.md#4-a-test-using-a-single-compressed-physical-resolvent) establishes the full upper bound.

Even at $\theta=1,\gamma=\sigma=0$, (7) would require the mean response to stay below half the ball energy to the specified accuracy, with a further allowance for the fixed-patch variance on the left if $\alpha>0$. The automatic inequality $D_0\le w_0$ only gives twice this leading term. On mixtures with $\xi$ bounded away from zero, $\bar w_0$ has order $\ell^3$, so replacing $o(\ell^4)$ by $o(\ell^3)$ loses the entire gain. The earlier [nested bare cubes](WILSON_BARE_BALL_PAIRS.md#1-a-family-of-slow-readings) lie in a different size regime and give no rate of this kind. Even a proof of (7) would still require review of the cited analytic arguments and the continuum reconstruction inputs.

## 6. Why equal mean energies alone do not prove the test

Here is a non-Wilson control with the same cofacial commutation rule. Give each oriented positive link $i$ six signs, one for each opposite parallel neighbor $j$. For each unordered opposite pair draw the two corresponding signs $x,y$ with probability $(1+\rho xy)/4$, $\rho=1-d^{-2}$. Pairs are mutually independent. A link update replaces its six signs given their opposite signs. Take a uniform passive choice of a pair throughout the torus, and $h=(x+y)/2$ on the chosen pair. This model has the translation and coordinate symmetries used in §3. It is a spin law without the Wilson gauge structure.

On a chosen pair the residuals are $(x-\rho y)/2$ and $(y-\rho x)/2$. Each squared norm is $\varepsilon=(1-\rho^2)/4$, and the cross inner product is $-\rho\varepsilon$. Every fixed link occurs with probability $2/(4n)$, giving $d^6\bar E_i=(2-d^{-2})/(8P^4)\le1$ for $P\ge1$. All separated mixed costs vanish. Also $Lh=h$. Exterior dependence can be reduced to the collar and a passive seed as in §3 for the direct ambient version.

For the two active rates $a=R^2p_{zi}, b'=R^2p_{zj}$, inversion in the span of $x,y$ gives
$$
     w_z=\varepsilon(a+b'),\qquad
     D_z=\varepsilon\frac{a+b'+2(1+\rho)ab'}
                                  {1+a+b'+(1-\rho^2)ab'} .
$$
As $R\to\infty$, $R/d\to0$, the ratio $D_z/w_z$ tends uniformly to one a fixed positive fraction of the radius inside the ball. There $a,b'$ diverge, $a/b'\to1$ and $(1-\rho^2)R^2\to0$. The remaining relative $w_z$ mass goes to zero as that fraction decreases to zero, by the profile Riemann sum. Hence $D/W\to1$. Furthermore
$$
       X/W=R^2(d_0-\rho o_0)/S=1+O(\ell),\qquad
       T/W=\tau X/W=O(R^{-2}),\qquad Y/W\to2
$$
at the radius of §1. Thus even with $\alpha=0$ the left side of (7) on this mixture divided by $\bar w_0$ is $(2+o(1))\theta+O(\ell)$, while $\bar w_0$ is comparable to $\ell^3$. The requested $o(\ell^4)$ fails since $\ell/\theta\to0$. This rules out an argument based solely on the balanced energies, Gram symmetries and the permitted commutations. In contrast the [Wilson pair estimate](WILSON_PARALLEL_LINK_BLOCKS.md#1-results) excludes a conditional two-link gap as small as $d^{-2}$ at these couplings even for arbitrary fixed exteriors.

[A second control](WILSON_ADDITIVE_NETWORK_CONTROL.md) keeps additive gauge invariance and a positive uniform gap on every induced graph of maximum degree at most three. It still fails the analogue of (7) in the regimes specified there. Neither control is a Wilson counterexample.

[Finite tests](scripts/wilson_shrinking_ball_checks.py) · [Results](data/wilson_shrinking_ball_checks.json) · [Lean deductions](UnifiedTheory/Audit/WilsonShrinkingBallBounds.lean) · [Axiom queries](scripts/CheckWilsonShrinkingBallBounds.lean) · [Replay](scripts/check_wilson_invariant_return.py)

The checks concern finite identities, normalizations, examples and scalar implications. They do not validate (7) on Wilson laws or formalize the limiting argument.
