# Local curvature at a weak stopping scale in arbitrarily large boxes

25 December 2026 AST · Conditional proof for review · [Marked estimate](WILSON_SYM27_MARKED_FLOW.md) · [Last steps](WILSON_SYM27_LAST_STEPS.md) · [Application to signals](WILSON_TERMINAL_SIGNAL.md)

## 1. What has to be uniform in the volume

Consider the isotropic four-dimensional $SU(2)$ Wilson integral at initial coefficient $B$ and the normalized auxiliary transitions in [the finite-range rule](WILSON_SYM27_QUIET_TEST.md#3-marks-that-can-be-charged-at-their-own-sites). Start with integer periods divisible by $2^j$ and use the parameter rule there, with fixed finite pin ratio $\alpha\ge4$ and sufficiently high fixed order. Write $b=b_j$ for the coefficient at the stopping level, $M$ for its site count and $m$ for its minimum period. We assume the analytical estimates specified in §2. In particular the uniform marked integration estimate has not had a complete independent check.

Here is a local consequence. Let $b$ be sufficiently large and $m\ge C_* b$ for a sufficiently large fixed $C_*$. There is **no upper bound on the number $M$ of sites** or on the depth $j$ apart from the run conditions. Take a fixed finite set of oriented faces in the final lattice, transported by fixed finite paths to a common root, or to separate roots for different components. Let $H$ be a bounded Lipschitz function of the transported vectors
$$
                       \sqrt b\,\operatorname{Im}U_p
$$
invariant under rotations at each root. Use the *actual* law pushed forward by the normalized transitions. Then
$$
 \boxed{\displaystyle
 \left|\mathbb E H-\mathbb E_{\mathcal G_j}H\right|
                  \le C_H(\log b)^{-1/2}.}                          \tag{1}
$$
For the Gaussian expectation use three independent real colors of the infinite-volume curl covariance of the flat quadratic action at depth $j$. Transports there are the identity in the chosen common linear frame. The pattern and test may be fixed after the pin rule, before taking $b$ large. The law is translation invariant on the final lattice, as used below. Without that invariance the conclusion holds for a uniform translation of the pattern.

The purpose is to keep (1) even when the estimated probability of **some** irregularity in the whole volume is close to one. The earlier [last-step regular integral comparison](WILSON_SYM27_LAST_STEPS.md#4-terminal-comparison-and-scale) has a total-volume cost there. Here all logarithmic comparison errors need only be small per site. The result also applies at $j=0$ with the ordinary Wilson action and no comparison errors.

## 2. Exact inputs to this deduction

We give the required bounds explicitly to separate this argument from the upstream analysis. Use normalized Haar measure. Suppress the global scalar $K_j$ in the unnormalized pushed density $W(U,\Gamma)$ with marked set $\Gamma$. Let $S=\sum_p(1-\operatorname{Re} U_p)$ and let $E_y$ collect its six prices based at a site. For some uniform constants $c,C>0$ use
$$
 \begin{split}
  W(U,\Gamma)&\le \exp[-b\mathcal B_j(U,\Gamma)+C S+C M/b],\\
  W(U,\varnothing)&\ge
       \exp[-b A_j(U)-C S-C M/b]\qquad
                         (\max_p|1-U_p|\le c).
 \end{split}                                                       \tag{2}
$$
Only allowed states need the upper estimate, all other densities being zero. On allowed states use
$$
 \begin{split}
     \mathcal B_j&\ge c(S+|\Gamma|),\\
     \mathcal B_j&\ge\sum_y \theta_\Gamma(y)a_j(y;U),\qquad
     a_j(y;U)\ge c E_y,\qquad 0\le1-\theta_\Gamma(y)
                      \le C e^{-c\,d(y,\Gamma)} .
 \end{split}                                                       \tag{3}
$$
At empty marks the last distance is infinite. These are the upper and empty-mark estimates from [marked flow (2)–(3)](WILSON_SYM27_MARKED_FLOW.md#1-statement-and-dependencies) with [blended action (8)](WILSON_SYM27_BLENDED.md). Indeed the earlier volume errors sum to $O(M e^{-c b})$ by taking the accuracy exponent larger than $\log(16)/\sigma$ for the compensated decrease $\sigma$. The site densities of the smooth remainder are $O(b^{1-P})$ with $P\ge2$. Each [fixed-order correction](WILSON_SYM27_FINITE_ORDER.md#1-what-is-retained) has at least two inserted faces and exponentially summable coefficients after clipping. Bounding the product by the mean of the first two squared chords times the clipped bounds on the rest gives $C S$ in total. Finally sufficiently small maximum curvature forces the empty-mark invariant. The inequalities apply to the density after summing the histories, regardless of the relative size of $M e^{-c b}$. The assumption on $m$ implies the earlier minimum period requirements since $b_{j-l}\le b+C(1+l)$.

Here are the precise quadratic and locality properties of the $a_j$ used below. Write $d$ for the additive curl, $D$ for the vertex gradient when needed. For a real one-color face array $z$ there is a translation invariant kernel $M_j$ on faces of the infinite lattice with
$$
      c I\le M_j\le C I,\qquad
        |(M_j)_{pq}|\le C e^{-c\,d(p,q)}.                            \tag{4}
$$
Use its periodization on tori. The quadratic action at the flat field is $\tfrac12\langle dA,M_j dA\rangle$ per color. The covariance in (1) is
$$
        \mathscr C_j=\iota(\iota^* M_j\iota)^{-1}\iota^* ,            \tag{5}
$$
where $\iota$ includes the closed subspace generated by finite curls into the face space. This is defined without an inverse at the zero momentum vertex mode.

We will use finite-range quadratic densities $q_y^{[h]}(z)$ with range $h$, uniformly bounded exponentially summable coefficients and
$$
     q_y^{[h]}(z)\ge c\sum_{p:\,\mathrm{base}(p)=y}|z_p|^2,\quad
     \left\|\sum_y q_y^{[h]}-\tfrac12 M_j\right\|_{\rm op}
                  \le C e^{-ch}.                                   \tag{6}
$$
For the norm identify the quadratic form with its matrix. If in a frame the links within range $h$ are exponentials of imaginary quaternions $u_e$, $\max|u_e|\le\epsilon$ sufficiently small, then
$$
    \left|a_j(y;U)-\sum_{\rm colors}q_y^{[h]}(du)\right|
                       \le C(\epsilon^3+ e^{-ch}).                  \tag{7}
$$
In (7) $du$ is taken separately in each color. Also $\sum_y a_j(y;U)=A_j(U)$ on the regular domain.

For clarity, (6)–(7) use the specific [site allocation](WILSON_SYM27_CLASSICAL_LOCAL.md#2-local-prices-and-conventions). The [positive reference](WILSON_SYM27_POSITIVE.md#2-a-uniformly-positive-extension-from-exact-two-forms) has a fixed positive Wilson part and exponentially localized squares. Keep the Wilson part and truncate the path rows before squaring. The remaining signed words have at least three insertions and contribute only at cubic or higher order. Their two positive quadratic counters at the word base and two compensating subtractions at the leaf bases must be retained **together**, truncating by the same whole-word rule. The subtraction has already been chosen to leave a positive Wilson component, so these finite forms are positive on all face arrays with the stated pointwise lower bound. The counters cancel upon summation over bases. The remaining full matrix is that of the positive squared rows plus the Wilson term, giving (4) and (6). A fixed fraction of $h$ for path lengths ensures all read links lie in range $h$. Tails per base and per entry row cost $O(e^{-ch})$, by summing all possible anchored translations in the exponential norm. On the kept paths Taylor expansion costs $C\epsilon^3$ after the same summation, since derivatives through order three require only polynomial factors in the lengths. At zero depth use the Wilson form alone. This derivation matters because a lower bound on the **sum** of the quadratic actions would not by itself give (6).

## 3. Independent boxes for the linear comparison

Put $\ell=\log b$, $s=\lceil\ell^4\rceil$, $h=\lceil C_0\ell\rceil$ with $C_0$ large enough for every needed exponential tail to be $O(b^{-4})$. Partition each cyclic side into intervals of $s$ to $2s$ vertices and use their Cartesian products $Q$. The number of links crossing boxes is $O(M/s)$. Use internal nearest-neighbor paths from a corner in coordinate order as a rooted spanning tree on each box. The remaining internal links are called free. Fix all these trees in Haar integrals of gauge-invariant functions, integrating the independent vertex rotations with mass one. This keeps probability Haar on the free links and crossing links.

For a box let $a$ be a real three-color link field zero on its tree. Let $z=da$ on the internal faces. The map from the free links to the curl space is a bijection. Indeed the square relations integrate any zero-curl field on this open rectangle to a gradient, and every additive gauge class has a unique tree representative. For one color write $X_Q$ for the internal curl space and $M_Q$ for the compression of the infinite $M_j$ to internal faces. Use the three-color Gaussian density in free link coordinates with quadratic cost
$$
           q_Q(a)=\tfrac12\sum_{\rm colors}\langle da,M_Q da\rangle.
$$
Denote this probability by $G_Q$. Write $d_Q$ for the number of free links, and absorb the linear Haar normalization by defining
$$
       Z_Q=(2\pi^2 b^{3/2})^{-d_Q}
                    \int_{\mathbb R^{3d_Q}} e^{-q_Q(a)}\,da .         \tag{8}
$$
In these coordinates $U_e=\exp(a_e/\sqrt b)$, and the remaining Haar factor on each link is $(\sin(|a_e|/\sqrt b)/(|a_e|/\sqrt b))^2$. Since the curl has bounded norm, integrating on the unit cube of each free link shows $\log Z_Q\ge-C |Q|\ell$.

One elementary Gaussian estimate will be useful. Write $a=A+D\psi$, where $D^*A=0$ for the open box and $\psi$ vanishes at the chosen root. Then
$$
           \max_e \mathbb E_{G_Q}|A_e|^2\le C,\qquad
              \max_x|\psi(x)|\le C s\max_e|A_e|.                    \tag{9}
$$
The second follows along tree paths. For the first, on the divergence-free subspace point evaluation on a link has norm at most $C$ in the curl norm by the [open cube linear estimate](WILSON_CUBE_COULOMB.md#2-estimates-for-linear-fields). The same proof works on the rectangles with comparable side lengths here. Alternatively the sum of curl and divergence squares is the sum of directional difference squares of the link components with Dirichlet ends along the component and free ends in transverse directions. For each component the normalized product sine and cosine modes are $O(s^{-2})$, with eigenvalues at least $c(1+|k|^2)/s^2$ when numbered in ascending order in each direction starting at zero. The diagonal of the inverse is bounded by $C s^{-2}\sum_{|k|\le 4s}(1+|k|^2)^{-1}\le C$. Restrict to $D^*A=0$ and use (4) for (9).

## 4. The lower integral including crossing links

Let $Z$ be the mass of $W$ after removing the scalar in §2. Restrict to no marks. In each box use (8) with $\max|A_e|\le \ell$. The lost Gaussian fraction per box is at most $C s^4 e^{-c\ell^2}$ by (9). On the retained event $|a_e|\le C s\ell$. In particular the exponential coordinates are injective and the internal Haar factors cost at most $C M(s\ell)^2/b$ in log.

Rotate internally to remove $D\psi/\sqrt b$ to first order. The rotated logarithms are $A_e/\sqrt b+O((s\ell)^2/b)$ by the two Taylor expansions of group multiplication. Given all internal links, require the crossing links in this new frame to lie within $1/\sqrt b$ of identity in log norm. This costs $C M\ell/s$ in log by invariance of the remaining independent Haar measures. Every link is now within $C\ell/\sqrt b$ in log norm. All tests for the empty-mark comparison hold.

By (6) and (7), at each base more than $2h$ from the box boundary the scaled quadratic error from linearizing the links and retaining the box field $dA=da$ costs at most $C(b^{-1/2}(s\ell)^3+b e^{-ch})$. Within $2h$ of the boundary both the log costs and the evaluated quadratic densities are $O(\ell^2)$ per base. For the box quadratic use zero extension of its internal faces in (6), allowing also bases just outside the box. Only $O(M h/s)$ base incidences are in the boundary layers. The non-leading $C S$ in (2) costs at most $C M\ell^2/b$. Summing and using $h\ell^2/s=O(1/\ell)$ gives
$$
                Z\ \ge\ e^{-C M/\ell}\prod_Q Z_Q .                 \tag{10}
$$
The small edge amplitudes in this step are needed **after** the open-box rotation. Using the tree links at the boundary directly in the crossing cost would lose the factor gained by the small fraction of crossings.

## 5. Upper integral and the price of a failed box

Call $Q$ good when it contains no mark and every internal plaquette has $|1-U_p|\le b^{-2/5}$. The other boxes are bad. A crossing plaquette need not pass any test in this definition. With $\varepsilon=b^{-1/16}$, reserve $\varepsilon b\mathcal B_j$ in (2). By (3) it absorbs $C S$ and still pays $c b^{1/5-1/16}$ **per bad box**. For this, an internal bad face or a mark is counted by just one box.

In a good box the tree representative has
$$
               \max_e|a_e|/\sqrt b\le C s^2 b^{-2/5}.
$$
For example reduce a root path followed by the link to the tree path to its endpoint by commuting successive coordinate legs through plaquettes. There are at most $C s^2$ exchanges, all internal, and the triangle inequality is unchanged by transports. The shortest logarithms and chords are comparable. This procedure is gauge fixing only, so the original Haar integral on the free links has the stated density with the sine factor at most one.

For sites at distance greater than $2h$ from the boundary retain the term $\theta_\Gamma a_j(y;U)$ of (3). There $\theta_\Gamma\ge1-O(e^{-ch})$. Use (7) in tree gauge. The scaled cubic error is $O(s^6 b^{-1/5})$ per base. We need a uniform floor at the other bases, even if $\theta_\Gamma$ vanishes. For this we use one extra local fact from [formula (8) of the blend](WILSON_SYM27_BLENDED.md#3-the-action-and-the-change-of-clearing-test). On unmasked sites $\Phi_y\ge E_y/2$ and $a_j(y)\ge c E_y$. Thus outside the fixed boxes of the marks each site retains $c E_y$ from its own two terms. At these boundary bases keep just the cost for faces internal to $Q$.

For the remaining masked bases of a good box, pay an equivalent internal cost from half the reserved mark budget. There are at most $C$ masked bases per mark, and each internal price of a good box costs at most $C b^{1/5}$ in scaled units, whereas each mark paid $c b^{1-1/16}$ from the reserve. This leaves (13) below available with a smaller constant. No crossing face is needed. Converting retained internal prices to squared additive curls costs the same cubic error. This local argument uses the pointwise structure of the blend in addition to (3).

The kept form, with one color displayed, is therefore
$$
     \widetilde q_Q(z)
       =(1-\varepsilon)(1-C e^{-ch})
                 \sum_{y\ {\rm interior}} q_y^{[h]}(z)
                      + c'\sum_{p\ {\rm boundary}} |z_p|^2,
                      \qquad z\in X_Q .                            \tag{11}
$$
Here $c'>0$ is sufficiently small and the last sum is over internal faces whose bases are not interior. Only internal faces occur in the first sum. The precision (twice the matrix of the quadratic) has a common positive lower bound on all internal faces by (6). Denote the resulting Gaussian in free coordinates by $\widetilde G_Q$.

Let $L_Q,\widetilde L_Q$ be the reference and kept precisions compressed to $X_Q$, and use trace norm $\|\cdot\|_1$. Uniformly in the boxes,
$$
 \begin{split}
   |\log\det\widetilde L_Q-\log\det L_Q|&\le C |Q|/\ell,\\
   \|\widetilde L_Q^{-1}-L_Q^{-1}\|_1&\le C |Q|/\ell .               \tag{12}
 \end{split}
$$
Indeed first sum the $q_y^{[h]}$ over all bases on the zero extension with the prefactor of (11). This gives a precision differing from $L_Q$ by $O(\varepsilon+e^{-ch})$ in operator norm. Replacing the boundary and exterior terms is a perturbation of rank at most $C |Q|h/s$ since only the faces in a layer of thickness $O(h)$ can occur. Its operator norm is bounded by (6) and positivity. This gives a trace norm difference within $C|Q|/\ell$ even after compression. Use the inverse identity and integrate the log determinant derivative on the segment, whose precisions have a common lower bound. For Gaussian integration in tree coordinates the common Jacobian of the linear bijection to $X_Q$ cancels.

The upper integral on a good box after taking the common small errors out is at most $Z_Q e^{C |Q|/\ell}$ by (12). On a bad one use Haar mass at most one, summing over its at most $2^{|Q|}$ mark sets. Relative to $Z_Q$ the cost including the reserve is at most
$$
        \exp[-c b^{1/5-1/16}+C |Q|\ell]\le \exp[-c' b^{1/5-1/16}].   \tag{13}
$$
All crossing Haar integrations cost at most one. The estimates are simultaneous on the original allowed states. We may now extend the good Gaussian integrals to all of their vector spaces and freely sum over the choices of bad boxes. In particular a small **density** of failures suffices, and the upper bound remains usable when the expected count of failures grows with $M$.

## 6. Comparing one box with the full curl space

Let $P_Q$ restrict to the internal faces and let $C_Q$ be the reference covariance in face coordinates, namely the inverse of $L_Q$ on $X_Q$, extended by zero on the orthogonal complement. We claim
$$
              \|P_Q\mathscr C_j P_Q^*-C_Q\|_1\le C s^3 .            \tag{14}
$$
Work on one color. In $M_j$ delete the entries connecting the internal faces to their complement, denoting the resulting block diagonal by $M'$. Both bounds in (4) as quadratic inequalities persist. The deleted part has trace norm $O(s^3)$ by summing the absolute entries by distance from the boundary. The resolvent identity on the closed curl space in (5) therefore gives $\|\mathscr C_j-\mathscr C'\|_1\le C s^3$, with the prime denoting the same construction for $M'$.

Now $P_Q\mathscr C' P_Q^*\le C_Q$. In the variational formula for a tested covariance at $u$ maximize $2\langle u,P_Q z\rangle-\langle z,M'z\rangle$ over the closed curl space. Restriction lies in $X_Q$ by finite-dimensional closedness. Dropping the exterior price and maximizing over $X_Q$ gives the assertion. The positive difference is bounded in trace using $M_Q\ge cI$. Its $M_Q$-weighted trace is
$$
   \dim X_Q-\operatorname{Tr}(M_Q P_Q\mathscr C_j P_Q^*)+O(s^3)
                      =O(s^3).
$$
Indeed $\dim X_Q=\#\{\text{internal links}\}-(|Q|-1)=3|Q|+O(s^3)$ by the gradient rank. For the other term one can insert the full product $M_j\mathscr C_j$ before restricting, again at a trace cost $O(s^3)$ by the boundary estimate. The trace over all six faces at a base of this translation-invariant product is three. To see this take the Fourier transform. Almost everywhere the curl image is the exterior product of a nonzero vector with the link space, of dimension three, and (5) makes the product an idempotent of that rank. Integration gives the trace per base and omitting noninternal faces costs $O(s^3)$. This proves (14).

Combine (12) and (14). There is a coupling of the good comparison curls and the restricted infinite Gaussian, costing at most $C|Q|/\ell$ in expected **total squared** distance. One way to see this for covariances $A,B$ is to use the upper matrix $A+(B-A)_+=B+(B-A)_-$. Couple each law to the larger one by adding independent Gaussian noise, then join over the larger law by conditional disintegration. The cost between the two smaller laws is at most $2\|A-B\|_1$. This also treats degenerate covariances.

## 7. The tilted integral

Rescale $H$ to be bounded by one. Put $F$ equal to the sum of its $M$ translates evaluated on the scaled transported curvatures, and $h_j=\mathbb E_{\mathcal G_j}H$. A good box contribution $F_Q$ uses just the centers whose entire pattern fits in $Q$. At most $O_H(M/s)$ terms of $F$ cross a boundary. In tree gauge on a good box we may replace the transported curvatures by $da$ at error at most $C_H s^4 b^{-3/10}$ per term. This is the second-order error of the fixed paths and faces with log size $O(s^2 b^{-2/5})$, multiplied by $\sqrt b$. Write $F_Q^{\rm lin}$ for the resulting sum.

By (12)–(14) and Cauchy–Schwarz,
$$
      |\mathbb E_{\widetilde G_Q} F_Q^{\rm lin}-|Q| h_j|
                 \le C_H |Q|/\sqrt\ell .
$$
Indeed each face enters a bounded number of translates. The same counting gives Lipschitz constant $C_H\sqrt{|Q|}$ in the Euclidean face norm. The modified covariance has bounded norm by §5. Gaussian concentration gives, for real $t$,
$$
 \log\mathbb E_{\widetilde G_Q}
       \exp\!\left(t[F_Q^{\rm lin}-|Q|h_j]\right)
                \le C_H |Q| (|t|/\sqrt\ell+t^2).
$$
For completeness the concentration bound for $L$-Lipschitz functions of standard normal vectors follows by taking two independent vectors $X,Y$ and applying Jensen to the difference $f(X)-f(Y)$. Express it as the integral of the derivative along $Y\cos u+X\sin u$ over $[0,\pi/2]$. Jensen in $u$ and independence of the derivative vector from the rotated input give log moment at most $\pi^2 L^2 t^2/8$. Approximation gives the Lipschitz case.

Use the upper integration in §5 with insertion $e^{t(F-M h_j)}$ for $|t|\le1$. For a bad box pay at most $2|Q|$ in log for all its centers, still absorbed by (13). The crossing terms and the good-box Taylor errors are within $O_H(M/\ell)$. The sum over bad sets contributes an extra log at most $M e^{-c b^{1/5-1/16}}$. Dividing by (10) gives
$$
           \log\mathbb E e^{t(F-M h_j)}
               \le C_H M(1/\ell+|t|/\sqrt\ell+t^2).                \tag{15}
$$
Use Jensen at $t=\pm1/\sqrt\ell$ and divide by $M$. Translation symmetry of the actual stopped law follows from the translation-covariant rule under whole-cell shifts at each step, including the order of thinning within a cell. This proves (1).

The argument avoids any regularity assumption on a density ratio within one particular patch after conditioning on the surrounding field. In (15) all errors are allowed to be extensive. This is why the estimate yields a local law but does not establish a small **total** Wilson pressure difference or a lower bound on the mass.

## 8. Simultaneous comparison of a whole layer

For the [spectral application](WILSON_TERMINAL_SIGNAL.md) we need more than fixed-pattern convergence. Use
$$
        Y_y=\exp(-b|\operatorname{Im} (U_{p_y})|^2),
$$
where $p_y$ has orientation 12 and is based at $y$. Put $V=M/N_t$ for the number of spatial sites in a layer, where $N_t$ is the time period, both at the stopping level. There is a coupling of one whole layer of $Y$ to a vector $Z\in[0,1]^V$ with
$$
   \mathbb E\sum_{x}|Y_{(x,0)}-Z_x|^2\le C V/\sqrt\ell,\qquad
   \log\mathbb E e^{u\cdot(Z-\mathbb E Z)}\le C|u|^2
                           \quad(u\in\mathbb R^V).                  \tag{16}
$$
The same constants work for arbitrary spatial periods under the size hypotheses of §1. The second estimate is for the marginal of the proxy vector, which can be chosen before any correlations with other layers are tested.

In detail, take the product of the independent Gaussian laws $\widetilde G_Q$ in §5 on **all** boxes. In their face variables evaluate $Z_y^{\rm all}=\exp(-|z_{p_y}|^2)$ on internal faces and use zero on crossings. Its map from independent standard normals to the whole array has Euclidean Lipschitz constant bounded independently of $M$. Indeed the covariance norm in these variables is uniformly bounded and the final scalar map has bounded derivative. The same is true for every subvector.

For every function $\varphi$ on $[0,1]^M$ of Lipschitz constant one in the sum of absolute differences,
$$
         |\mathbb E\varphi(Y)-\mathbb E\varphi(Z^{\rm all})|
                            \le C M/\sqrt\ell .                      \tag{17}
$$
To see this insert $\exp(t[\varphi(Y)-\mathbb E\varphi(Z^{\rm all})])$ in §5, $|t|\le1$. In the extended good Gaussian integrals compare each internal value by the tree Taylor bound of §7. For a bad box add an independent Gaussian with the same law that would have been used had it been good. Altering all values in such a box costs at most $|Q|$, still paid in (13). Replacing crossing values costs $O(M/s)$. These pointwise estimates allow the use of a **single** product Gaussian expectation independent of the set of bad boxes, even though the function need not be a sum. Its log cost is at most $C t^2 M$ by the Lipschitz bound $\sqrt M$ for $\varphi$ in Euclidean distance. The argument of (15) proves (17).

By the coupling formula for the distance with cost $\sum_y|Y_y-Z_y^{\rm all}|$, (17) gives a coupling with mean cost at most $C M/\sqrt\ell$. One can also deduce the formula by rounding the two arrays to finite nets, using finite transport duality and returning to the compact cube. On a common finite metric space any feasible dual pair can be replaced by a Lipschitz function and its negative using the infimum of cost minus the second potential. Rounding and restoring the marginals costs at most twice the mesh radius. Now some time layer has expected cost at most $C V/\sqrt\ell$, which also bounds the squared distance because the entries are in $[0,1]$. Translate **the measured layer** to zero by stationarity, retaining the selected Gaussian marginal as the proxy law. Its concentration estimate follows by applying the Gaussian argument to $u\cdot Z$. This proves (16) without a random mixture of different Gaussian layer laws.

At fixed fine spatial periods one may let the time period tend to infinity through compatible multiples in (16). The law of the observed layer converges whenever its forward generating rule depends on just a fixed finite slab at these cutoffs. Indeed the periodic Wilson marginal on such a slab converges to the stationary law by the positive compact transfer, with uniform convergence on bounded tests by trace norm and insertion domination. Take a further weak limit of the couplings on the compact product cube. Both inequalities pass to it by continuity. The limiting proxy need only have the displayed concentration, with no Gaussian representation required thereafter.

