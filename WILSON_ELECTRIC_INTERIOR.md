# Neutral cylinder ratios suffice for a local Wilson mass bound

1 January 2027 · Analytic proof for review · [Ordinary three cylinders](WILSON_MARKED_CUT.md) · [Neutral comparison](WILSON_NEUTRAL_AUDIT.md) · [Several fitted levels](WILSON_HANKEL_CYLINDERS.md) · [Sector obstruction on short boxes](WILSON_TWISTED_CLOCK.md)

**Result.** For the defining $SU(2)$ Wilson family with a supplied final record, the ordinary local mass test can use just the electric-neutral **three-cylinder ratio**. It needs neither dominance of the neutral sector nor a simple leading neutral level in the limit. The argument also works for the multiple-level and movable-clock test below. The pressure upper bound in that test remains open.

There are two important points. First, the phase data in the pinned record give a short proof of the rotation step for marked twists. Second, the comparison with the ordinary law works on **spectral intervals of local observations**. It allows multiple ground states before phase selection and does not require a uniform sup bound on a renormalized lattice observable.

## 1. Statement

Take the family, extraction and unselected hierarchy of [the physical comparison](WILSON_PHASE_TRANSFER.md) with a record $\texttt{F : YM.Spec.Final C f S}$. Use the defining $SU(2)$ normalization, half-trace coefficient $b>0$, probability Haar and identical measured $b$ on every cylinder. As usual $P$ is the retained physical period, $D$ the ticks per unit and $L=PD$ the three spatial periods in ticks. Write $T$ for the positive symmetric gauge-projected tick transfer, $Q=T^D$. No Perron normalization is required. Write $U_g$, $g\in\mathbb F_2^3$, for the commuting center flips through the three spatial seams. Put
$$
 J=\tfrac18\sum_g U_g,\quad Z(s)=\operatorname{Tr} T^{sD},\quad
 N(s)=\operatorname{Tr} J T^{sD}
     =\tfrac18\sum_g Z_g(s),\qquad Z_g(s)=\operatorname{Tr} U_g T^{sD}.
$$
All lengths $s$ of partitions are in physical units with positive integer tick count. Each $Z_g$ is a positive Wilson integral with a temporal closing twist. In particular $Z/8\le N\le Z$. The projected trace $N$ is measured by averaging unnormalized positive integrals.

Suppose $p\ne0$ is in the support of a diagonal momentum measure of the designated physical actor, or of an attached phase, and $M$ is its invariant mass. For each $E>M$ eventually in retained periods and then eventually in retained meshes,
$$
 \boxed{\displaystyle
   V^0(P,d)=1-\frac{N(P+2d)^2}{N(P)N(P+4d)}>e^{-EP}
                       \qquad(d\ge1,\ d\text{ integer}).}             \tag{1}
$$
In particular the [ordinary mass test](WILSON_MARKED_CUT.md#test-2-three-cylinders-at-one-spatial-volume) with $N$ replacing $Z$ gives the same full physical rate. To obtain a floor $a>0$, require $V^0(P,1)\le e^{-EP}$ at arbitrarily late retained periods and arbitrarily late meshes there, for each $0<E<a$. The vacuum and nontriviality conclusions use the same upstream data as the ordinary test. No bound on any $Z_g/Z$ is needed. The criterion does not assert that the full finite transfer has a gap.

More generally fix $K\ge1$, take $0<t<2P$, $0=d_0<d_1<\cdots<d_K$ as in [the Hankel calculation](WILSON_HANKEL_CYLINDERS.md#1-measurements-and-result), so $tD$ is even and $d_iD$ integers. Define
$$
 \mathcal R^0_K(t,d)=\frac{N(2P-t)}{N(P)^2}
       \inf_{c_0=1}\sum_{\alpha,\beta=0}^K
                 c_\alpha c_\beta N(t+2d_\alpha+2d_\beta).
$$
The coefficients are real. There is a constant $C_{p,E,K}>0$ such that on the same type of tail
$$
 \boxed{\displaystyle
    \mathcal R^0_K(t,d)\ge C_{p,E,K}\min(1,d_1)^{2K}e^{-Et}
                         \quad\text{simultaneously in }t,d .}        \tag{2}
$$
Taking $K=1,\ t=P$ yields (1) by first using an exponent strictly between $M$ and $E$. This allows a test at $t\sim\alpha\log P$ with a power of $P$ in place of an exponential in $P$, provided the displayed normalization is retained.

## 2. Rotation from the supplied phase resolution

Use [the marked-cut construction](WILSON_MARKED_CUT.md#one-slab-for-every-fixed-finite-set-of-delays), with the true Haar integral directly at fixed cutoff. Each letter is independently localized by a smooth unit-mass bump with radius tending to zero. All words in this section are fixed, with distinct points within each word. They may be translated by fixed integers and transformed by coordinate symmetries with their label action. Use the ordered limits of mesh, then period, then localization. An $o(1)$ below means a bound vanishing in that order, also for finitely many fixed words simultaneously. No twisted limit is assumed.

Write $\sigma_g$ for insertion in $Z_g(P)$ divided by **$Z(P)$**, and $\sigma=\sigma_0$. Let $B$ be a separated word, including a product of two words in disjoint half-spaces. For any signed coordinate permutation $R$ we have
$$
                    \sigma_g(B)-\sigma_g(RB)=o(1).                   \tag{3}
$$
This is the fixed-word rotation comparison of [the neutral audit](WILSON_NEUTRAL_AUDIT.md#4-rotating-a-marked-twist-in-the-limit), here using the receiving characters directly.

Translate $B,RB$ by a fixed integer time so they fit strictly inside a fixed positive slab of integer width $w$. This leaves the expectations unchanged. Closing the twist can be done outside all fixed supports and translated with the marks. Equivalently commute it through free time. The finite stencil and signed covariance are supplied by $\texttt{Family.localO}$ and $\texttt{Family.rotated}$ in $\texttt{YM/Source/Construction.lean}$. In particular the localization of a rotated word can be exactly the rotated localization.

In the unselected chamber let $P_{\rm gr}$ be ground projection, $\Omega$ the constant word, $v_B,v_{RB}$ the vectors of the translated words. Write $B^\flat,(RB)^\flat$ for their compressed placement slots in the ground algebra. By the placement identity on the empty word,
$$
          P_{\rm gr}(v_B-v_{RB})=\big(B^\flat-(RB)^\flat\big)\Omega .
$$
The certificate $\texttt{F.phase.phase}$ in $\texttt{YM/Spec/Closed.lean}$ gives $\texttt{Selection.Certificate}$ of $\texttt{YM/Phase/Mixture.lean}$. Its fields $\texttt{chosen}$ and $\texttt{states}$ give equality of the two slot values at **every** character by the receiving formula and the signed symmetry $\texttt{Table.Basic.mirror}$ on distinct points. For $H=B^\flat-(RB)^\flat$, the field $\texttt{decomposition.ground}$ applied to $H^*H$ therefore gives $\|H\Omega\|^2=0$. This uses no assertion of a single unselected vacuum.

At finite cutoff let $A$ be the insertion of the translated difference on the slab. Use a joint eigenbasis of $Q,U_g$, with positive eigenvalues $\lambda_i$ of $Q$ on the physical space and weights $\pi_i=\lambda_i^P/Z(P)$. Zero modes can be removed with free padding. Write $\chi_i(g)$ for the sign. For every fixed nonnegative integer $n$ with enough free space,
$$
 \begin{aligned}
 |\sigma_g(B-RB)|^2
    &=\left|\sum_i\pi_i\chi_i(g)\lambda_i^{-w}A_{ii}\right|^2\\
    &\le\sum_i\pi_i\lambda_i^{-2w}|A_{ii}|^2\\
    &\le Z(P)^{-1}\operatorname{Tr}(A^*Q^n A Q^{P-2w-n}).
 \end{aligned}
$$
Only ordinary separated products occur on the right. At each fixed $n$ the ordered limit is $\langle v_B-v_{RB},\mathcal T(n)(v_B-v_{RB})\rangle$ for the unselected heat semigroup $\mathcal T$. These products are admissible even if two centers after a rotation have the same time coordinate, since their four-dimensional positions remain distinct. The ordered smearing limit is supplied by $\texttt{F.room.ordered}$, followed by continuity on separated configurations. Let $n$ tend to infinity last. The ground projection result proves (3).

## 3. The factor eight, applied to polynomials of a delay

For a fixed finite linear combination $A$ of positive-time word observations, use $B=(\Theta A)A$, with the lattice reflection of the negative occurrence and independent smearing variables. Denote $v_g=\sigma_g(B)$. The numbers $v_g$ are real by the reflected trace and the commuting self-adjoint flip on the free arc. We have
$$
              \tfrac18 v_0-o(1)\le \tfrac18\sum_g v_g\le v_0.      \tag{4}
$$
The upper estimate follows by dropping $J$ in the positive trace. For the lower estimate rotate $B$ by a quarter turn taking time to spatial direction $i$. By (3) its expectations differ from $v_g$ by $o(1)$. Read the rotated reflected product in the $i$ clock. For $g_i=0$ the twists are static spatial signs, with identical spatial weights in every slice. Adding $e_i$ inserts a commuting seam involution at closing. The two projections onto its signs give nonnegative traces of the reflected product, as in [the transverse calculation](WILSON_NEUTRAL_AUDIT.md#3-which-seams-can-be-avoided). Thus $v_g\ge |v_{g+e_i}|-o(1)$. Pair all terms in component one. The pair containing $v_0$ contributes at least $v_0-o(1)$ because $v_{e_1}\ge-o(1)$ by component two. All other pairs contribute at least $-o(1)$. This proves (4).

For an individual word let $A$ now denote its insertion of physical width $W$ in the original clock. Its spatial support and that of every fixed translate fit away from the three seams for late periods and meshes. Flipping the seams on every cut in the slab commutes with $A$ because all temporal plaquettes see both flips and the marked stencils see neither. On the physical slice moving a seam changes it by a vertex gauge. Thus the projected reflected sum restricts **both** eigenvalue indices to the neutral space.

Define the two positive measures
$$
  \nu=\sum_{ij}\pi_j \lambda_j^{-2W}|A_{ij}|^2\,
                        \delta_{(\lambda_i/\lambda_j)^2},\qquad
  \nu^0=\sum_{i,j\ {\rm neutral}}\pi_j\lambda_j^{-2W}|A_{ij}|^2\,
                        \delta_{(\lambda_i/\lambda_j)^2}.
$$
These use the ordinary denominator throughout. The neutral coordinates are taken in a joint eigenbasis of the flips. Write $\mu$ for the spectral measure of $\mathcal T(2)$ on the unselected vector of the word. For every fixed real polynomial $f$,
$$
  \int f\,d\nu\longrightarrow\int f\,d\mu,\qquad
  \liminf_{\rm ordered}\int f^2\,d\nu^0\ge\tfrac18\int f^2\,d\mu . \tag{5}
$$
Indeed the first moments are the ordinary pair readings at delays $2n$. For the second assertion apply (4) to the linear combination obtained by replacing $z^n$ by a time translate of the word through $2n$. In the common enlarged slab the new insertion has entries $\lambda_i^{2n} A_{ij}\lambda_j^{W'-W-2n}$, with $W'$ the enlarged width. The factor $\lambda_j^{-2W'}$ leaves exactly the indicated square of the polynomial in the squared ratio. All powers and delays used to prove (5) are fixed before taking limits.
For every open interval $I\subset (0,1)$ the consequence needed here is
$$
               \boxed{\displaystyle
        \liminf_{\rm ordered}\nu^0(I)\ge\tfrac18\mu(I).}              \tag{6}
$$
To verify it take $0\le h\le1$ continuous with compact support in $I$, and a real polynomial $f$ uniformly close to $h$ on $[0,1]$. The measures $f^2\nu$ converge weakly to $f^2\mu$. Indeed all their moments converge by (5), the first moment gives tightness, higher moments give uniform integrability of each fixed lower power, and every weak limit is supported in $[0,1]$ by the bounds on its limiting moments. Polynomial approximation on that compact set gives uniqueness. Equivalently these assertions can be checked on every sequence along which increasingly many moment errors go to zero. Any failure on cofinal ordered witnesses would give such a sequence by finite intersection of the moment tails.

Since $0\le\nu^0\le\nu$, the contribution to $\int f^2\,d\nu^0$ from outside $I$ has upper limit at most $\int_{I^c} f^2\,d\mu$ by the closed-set bound. This avoids treating the finite squared ratios as bounded by one. Divide the remaining lower bound from (5) by $\max(1,\sup_{[0,1]} f^2)$, take the approximation error to zero and exhaust $I$ by compact subsets. This proves (6). It compares the spectral weight of local observations. There is no claim comparing individual charged energies with neutral energies at finite cutoff.

## 4. From local intervals to unmarked neutral cylinders

Fix the support point and $E$ from §1. The [boost and compression argument](WILSON_HANKEL_CYLINDERS.md#5-a-finite-collection-of-spectral-intervals) applies to the **ordinary** unselected chamber. Choose $1+K(K-1)/2$ open energy intervals $I_l$ with disjoint closures inside $(M,E)$. Each has nonzero projection in the selected chamber by boosting the support point. Each also has nonzero projection in the unselected chamber. To recall why, if a transformed interval $J_l=e^{-2 I_l}$ had zero unselected projection, any polynomial $f\le \mathbf 1_{J_l}$ on $[0,1]$ would give $f(\mathcal T(2))\le0$. Compress its quadratic form after a word placement to the ground algebra using the translated reflected squares. The receiving character preserves this inequality by [character positivity](external/yang_mills/ThreeReadings/CharacterTransfer.lean) and identifies the resulting moments with those of the selected word by [the placement identities](external/yang_mills/ThreeReadings/WilsonPhaseTransfer.lean). A selected word with positive mass on $J_l$ and a polynomial minorant with positive integral give a contradiction, by uniform approximation of a continuous bump from below.

By density choose an ordinary word for each interval with $\mu_l(J_l)>0$. Equation (6) now gives constants $c_*>0$ and $B_*<\infty$ such that eventually, simultaneously for these finitely many words,
$$
   \nu_l^0(J_l)\ge c_*,
   \qquad B_l^2=\frac{\operatorname{Tr}((A_l^*A_l)^2 Q^{P-4W_l})}{Z(P)}
                 \le B_*^2.                                     \tag{7}
$$
For the second bound use the ordinary four separated occurrences of the marked-cut argument. No twisted convergence hypothesis was introduced. Fix one sufficiently large localization index in (7). The resulting estimates hold eventually in period and then in mesh, independently of $t,d,c$.

Here are the finite inequalities, so that the normalization in the neutral projection can be checked. For one such word, on the neutral indices set
$$
 L_{ij}=\sqrt{\pi_j}\,\lambda_j^{-2W}|A_{ij}|^2,\quad
 w_{ij}=\sqrt{\pi_j}\,L_{ij},\quad r_{ij}=\lambda_i/\lambda_j .
$$
Then both its row sums and column sums have $\ell^2$ norm at most $B_*$. Dropping the restriction can only increase them. For the full list the squared column bound follows by retaining the diagonal in $\|\operatorname{diag}(\sqrt{\pi_j}\lambda_j^{-2W})A^*A\|_{\rm HS}^2$. The row bound uses the diagonal of $A\operatorname{diag}(\sqrt{\pi_j}\lambda_j^{-2W})A^*$ followed by trace Cauchy–Schwarz. The formulas apply to the compact integral transfer by Hilbert–Schmidt expansion, or first to finite spectral compressions of the diagonal sums and then by monotone convergence. Each insertion is bounded at fixed cutoff, its norm need not be bounded as the mesh is refined.

Put $g(x)=\sum_{\alpha=0}^K c_\alpha x^{2d_\alpha}$ with $c_0=1$, and let $\mathcal R^0(t,d;c)$ denote the expression before the infimum. For each word the two sums
$$
 \sum_{ij} w_{ij} r_{ij}^{t/4}\sqrt{|g(\lambda_i)|},
 \qquad \sum_{ij} w_{ij} \sqrt{|g(\lambda_j)|}
$$
are bounded by
$$
 B_*\left[\frac{N(2P-t)}{Z(P)^2}
                  \sum_{i\ {\rm neutral}}\lambda_i^t g(\lambda_i)^2\right]^{1/4}
                  \le B_*\,\mathcal R^0(t,d;c)^{1/4}.              \tag{8}
$$
Indeed write the first sum as $Z(P)^{-1/2}\sum L_{ij}u_i v_j$ with $u_i=\lambda_i^{t/4}\sqrt{|g(\lambda_i)|}$ and $v_j=\lambda_j^{(2P-t)/4}$. Weighted Cauchy–Schwarz and the two marginal bounds give (8). For the second sum put both factors on $j$. In the last inequality use $N(P)\le Z(P)$.

Choose $0<\eta<1/2$ small enough that $2\eta$ is below the intervals and $4\eta$ is smaller than each gap between them. The [real exponential polynomial estimate (9)](WILSON_HANKEL_CYLINDERS.md#4-separating-the-fitted-levels) covers the values of $\log x$ for which $|g(x)|<\epsilon_K$ by $K$ intervals of radius $\eta$, where
$$
             \epsilon_K=\frac{\min(1,2d_1\eta)^K}{3^K K!}.
$$
There are at most $K(K-1)/2$ positive differences of their centers. Consequently at least one $I_l$ cannot be achieved by $-\log r_{ij}$ when both endpoints have $|g|<\epsilon_K$. For that word, add (8) on the pairs in the selected interval and use $r_{ij}>e^{-E}$ and (7) to get
$$
       c_*e^{-Et/4}\sqrt{\epsilon_K}\le 2 B_*\,\mathcal R^0(t,d;c)^{1/4}.
$$
The choice of interval may depend on the fit. Taking fourth powers and the infimum proves (2). In the one-level case the separation step needs only $1-r^{2d}\le |1-c\lambda_i^{2d}|+|1-c\lambda_j^{2d}|$ for $r=\lambda_i/\lambda_j\in(0,1)$. This proof does not infer a centered gap across possible unselected ground states. It uses only open positive bands.

## 5. Which other traces suffice

There is a finite comparison with any positive power sum $D_*(s)$ containing the neutral list with its multiplicities. If $D_*(P)\le C N(P)$ then
$$
       \mathcal R^0_K(t,d)\le C^2\mathcal R^{D_*}_K(t,d),\qquad
              V^0(P,d)\le C V^{D_*}(P,d).                          \tag{9}
$$
Indeed the numerator at each trial fit is a nonnegative weighted sum of squares, and also $N(2P-t)\le D_*(2P-t)$. At $t=P$ one common factor cancels. In particular one may use any of the ordinary, all-magnetic neutral or matching electric and magnetic sums of [the twist comparison (3)–(5)](WILSON_MATCHING_TWISTS.md#2-matching-the-two-fluxes), with $C=8,64,64$ respectively. Neither the sign in the matching sum nor differing magnetic top values cause a problem once the three clocks are evaluated as powers of that one direct sum. This connects the earlier finite symmetric trace tests to the supplied local phase record. Equation (1) itself only uses eight positive temporal closings on each geometry.

The neutral version of [the forest restoration](WILSON_ROW_UPPER.md) has the same excisable interval. All its edge convolutions commute with simultaneous seam flips, and the rank-one endpoint is neutral. Insert $J$ throughout. For (5) of that calculation the one-row numerator can only decrease because the omitted operator is positive semidefinite and commutes with $J$, and $N(s)\ge Z(s)/8$. Thus the estimate there holds with $8 A(\delta)$ in place of $A(\delta)$, still giving an $o(1)$ error on removing $y=o(b L^{-3/4})$ at fixed $P$. The same factor works in the logarithmic estimate by restricting the single-row harmonic probability to the neutral component before normalizing. It is a bound on the initial part of the restoration only.

**Why the change can matter.** On an abstract eight-point space take the product of three independent uniform reversible two-state kernels with nonconstant eigenvalue $e^{-1/P}$ each, and let the three flips act on the bits. Then $N(s)=1$ and $Z(s)=(1+e^{-s/P})^3$. At the measurement time every nontrivial twist ratio equals $\tanh(1/2)^{|g|}$. The ordinary residual at $d=1$ is asymptotic to $12e/(1+e)^2P^{-2}$, whereas the neutral residual vanishes. This illustrates the difference between the tests for positive transfers. It is not a model of the Wilson local hierarchy. Establishing a small neutral residual for the actual refining family is the remaining infrared question.
