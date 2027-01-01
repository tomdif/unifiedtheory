# A finite-range curvature test with a strict interior margin

23 December 2026 · Research proof for review · [Dissipation](WILSON_SYM27_DISSIPATION.md) · [Weighted comparison](WILSON_SYM27_BLENDED.md) · [Grouped interpolation](WILSON_SYM27_SMOOTH_TRANSPORT.md#3-profile-estimates-with-an-exponent-independent-of-group-size)

## 1. Why change the test?

In a marked step one integrates $U$ with $V$ fixed. Let $T_i(V)=\widehat U_i(V)$ denote stationary interpolation from level $i+1$ to level $i$ in the cell tree gauge, with its usual real extension. One doubling need not contract the largest face amplitude. Even if the output has no marks, a domain defined by a single threshold on faces might cut through the center of the fluctuation integral. We give a finite-range replacement for that test. It has a strict margin for one backward step and still permits a fixed positive action charge for new marks. All the auxiliary probabilities below are normalized in the forward direction, from $U$ to $V$.

Use $e_p(U)=|1-U_p|/\sqrt2$ in unit quaternions, $m_z(U)=\max_{p:z}e_p(U)$ over the six based faces, and $m(U)=\sup_z m_z(U)$. These amplitudes are uniformly Lipschitz in their links. Use maximum distance and the previous projections $\pi$ to coarser cells. Constants may depend on the fixed stationary family bounds, pin coefficient and thresholds, never on depth. We always take periods large enough for the fixed neighborhoods below.

## 2. A test using finitely many virtual refinements

Choose $1<\gamma<2$ and a sufficiently large fixed $a$ so that $C(\gamma/2)^a<1/8$, where $C$ is the linear coefficient of the amplitude bound (7) of the grouped interpolation proof. Its constants are uniform in the initial level. For $0\le h\le i$ put $S_{i,h}=T_{i-h}\circ\cdots\circ T_{i-1}$ with the empty product equal to the identity. On a sufficiently small amplitude ball we have
$$
        \gamma^a m(S_{i,a}U)\le \tfrac14 m(U),\qquad i\ge a.          \tag{1}
$$
This follows by shrinking the ball to absorb the fixed quadratic error. All the shorter strings are defined and uniformly Lipschitz there. The chord-to-amplitude conversion changes only the quadratic constant.

For a local version use $T_i^{[N]}$ obtained by keeping shifts in the stationary word construction of length at most $N$, keeping the real clipping and the same group exponential and pullback. Use the charged length before path cancellation. These maps are gauge covariant in the rooted convention and leave a flat field flat. They have a common Lipschitz bound in the sup link metric and differ from $T_i$ by $C e^{-cN}$ there, by the weighted words and their marked versions. It is enough to keep the terms whose **paths** stay within radius $N$ using their absolute convergence, or to evaluate the shifts by a local clamping of the field about their cell with the same estimate. All maps here use the globally clipped real shifts on arbitrary fields. A face with a flat neighborhood covering all its readings in such a map is flat, by the pullback formula and the vanishing shifts. Denote the corresponding strings by $S^{[N]}$.

Choose a fixed $0<\epsilon<1$ so that $(1+2\epsilon)/\gamma<1-2\epsilon$. Take $\tau>0$ small enough for (1) on $m\le(1+2\epsilon)\tau$, and $N$ large after $\tau$. Put
$$
 Q_i(z,U)=\max_{0\le h\le\min(a-1,i)}
       \ \gamma^h\!\!\max_{\pi^h y=z} m_y(S^{[N]}_{i,h}U).           \tag{2}
$$
This includes $m_z(U)$. It is a maximum of finitely many nonnegative amplitudes with smooth squared values and uniform fixed derivative bounds. There is a common finite reading radius $N_1$ and a common Lipschitz constant. Choose $N$ so the error of every string of length at most $a$, in the amplitude bounds after multiplying by $\gamma^h$, is at most $\epsilon\tau/8$. This is possible by a fixed telescoping sum. Increase $N$ also for the comparisons below.

**Local implication.** There are fixed $N_2$ and $r>0$ for which
$$
 \begin{split}
 Q_{i+1}(z,V)&\le(1+\epsilon)\tau
                 \quad\text{for }d(z,\pi y)\le N_2,\\
 d(U_h,T_i(V)_h)&\le 2r
                 \quad\text{on the links read by }Q_i(y,U)
       \quad\Longrightarrow\quad
 Q_i(y,U)\le(1-\epsilon)\tau.                                         \tag{3}
 \end{split}
$$
Here and below the distance of links is the quaternion chord. We can replace the center in the second test by a further truncation of $T_i$ with uniform error less than $r$, reducing $r$ beforehand.

First replace $U$ in the reading set by $T_i^{[N]}V$. The resulting errors in $Q_i$ are at most $\epsilon\tau/2$ by uniform Lipschitz continuity, increasing $N$ and decreasing $r$. The terms in (2) for this new field with $h+1<a$ are bounded by $\gamma^{-1}Q_{i+1}(\pi y,V)$. A term with $h+1=a$ occurs only for $i+1\ge a$. For it complete a sufficiently large cube about $\pi y$ by clamping site coordinates to the cube on the cover. Every face of the completion is an old face or collapses. Its maximum amplitude is at most $(1+\epsilon)\tau$ since those $Q_{i+1}$ include the original faces. Take $N_2$ large enough that every path of the truncated string used at this base stays inside the cube. By (1) and the string error that last term is bounded by $\gamma^{-1}((1+\epsilon)\tau/4+\epsilon\tau/8)$. These estimates imply (3). This proof includes early levels where the strings are shorter.

There are $N_3$ and $0<\eta_0<1$ such that $Q_i(z,U)>\tau$ implies
$$
                m_y(U)\ge\eta_0\tau
                   \quad\text{for some }d(y,z)\le N_3.              \tag{4}
$$
Indeed clamp a cube containing the finite reading set. On fields of maximum amplitude $u$ sufficiently small, the one-step clipped shifts are $O(u)$ by keeping one face in their words, uniformly in their location. A pullback face is flat or an original face, so the amplitude after any of the finitely many steps is at most $C_a u$. Use $u=\eta_0\tau$ and choose $\eta_0$ small enough. This also follows by bounding the transported loops in the fixed cube by its elementary faces.

## 3. Marks that can be charged at their own sites

Define
$$
 \begin{split}
 D_i^{\rm test}(U)
   &=\{y:m_y(U)\ge\eta_0\tau,\ 
                   Q_i(z,U)>\tau\text{ for some }d(z,y)\le N_3\},\\
 I_i(U,\Gamma)
   &=\mathbf1\{D_i^{\rm test}(U)\subseteq B_{B_0}(\Gamma)\}.           \tag{5}
 \end{split}
$$
The symbol $D_i^{\rm test}$ is unrelated to the finite-order action. Then $I_i=1$ implies $m_y\le\tau$ outside the boxes and $Q_i(z,U)\le\tau$ at distance greater than $B_0+N_3$ from the centers. The latter follows from (4), including when there are no centers. At every site in $D_i^{\rm test}$ the local face price is at least $(\eta_0\tau)^2$. Consequently it is possible to mark **the witness** instead of the site where a refined face was large. A large test region does not require increasing the repair box.

At initialization set $\Gamma_0=D_0^{\rm test}$. For a transition, retain and repair input centers as in [§3 of the weighted comparison](WILSON_SYM27_BLENDED.md#3-the-action-and-the-change-of-clearing-test), using (5) as the state condition. Generate $V$ by the same normalized Haar pin laws with the repaired centers. The following version of the thinning rule commutes with translations by whole coarse cells.

* On the retained fine centers perform a greedy selection for separation **greater than one** in maximum distance. Process the 16 within-cell offsets in a fixed order. Accept a candidate unless an already selected fine center is at distance at most one. Within each offset all distances are at least two, also across the even fine periods.
* Project the selected centers to their coarse cells to give $\Gamma^c$. Distinct selected centers necessarily project to distinct cells. Every retained center projects within one of a selected image. Every selected ancestor has fine distance at least two from every other selected ancestor.

The coverage inequality of the dissipation proof holds since $(h+B_0+1)/2+1\le B_0$. The proof of the mark reserve uses only this coverage, the bounded distance to a selected image, distinct images and the fact that two selected fine centers at distance $d$ have images at distance at most $\lceil d/2\rceil\le d-1$. All these conditions hold. No global coloring depending on the torus is needed.

Take a fixed small $\tau_*$ for the dissipation inequality and choose $\tau$ above much smaller than $\tau_*$. Given the coarse links and the repaired field, draw independent bits on coarse links with success probability $p(w_l^2)$, where $w_l^2=1-\operatorname{Re} Z_l$ is the pin price. Use a smooth $[0,1]$ function equal to zero for $w_l\le\tau_*/2$ and one for $w_l\ge\tau_*$. On sites outside the inherited boxes put a center of type $P$ if any link of a based face has a success. Otherwise put a center of type $F$ if the site belongs to $D_{i+1}^{\rm test}(V)$. All these tests are simultaneous. Set $\Gamma'=\Gamma^c\cup P\cup F$. This ensures $I_{i+1}(V,\Gamma')=1$. Summing the bits and the recorded marks at fixed $U,\Gamma,V$ gives weight one. The measurable choice in a polar singularity can use a fixed path of the original rule, taken gauge covariantly.

One can equivalently record just the marks, imposing $I_{i+1}$ as an exterior factor. Inside the final boxes check all the decisions just described. Outside those boxes there are no $F$ decisions left to check when $I_{i+1}=1$, and one must require the relevant bits to be zero. A bit used by several sites is always integrated **once**. Outside the inherited boxes, a no-$P$ test costs a product of the indicated single-link failure probabilities over the union of its links. More generally sum the finitely many allowed bit patterns locally. In particular on a piece with no output marks, after stripping $I_{i+1}$, this part is smooth as a function of $V$ at fixed physical $U$. It is identically one on a sufficiently quiet tube by (5) of [the excision estimate](WILSON_SYM27_EXCISIONS.md#2-room-between-the-thresholds). By (3), away from output marks and large displacements, the unmasked input test in (5) is automatic. This remains true for the relaxed output bound $(1+\epsilon)\tau$ on every test in its fixed neighborhood. The two assertions use only fixed enlargements and a sufficiently small $r$.

## 4. The energy and the smooth extension of a free event

Keep the proof of [the blended inequality (1)](WILSON_SYM27_BLENDED.md#1-a-one-step-inequality-with-constants-independent-of-the-scale) with the following choices.

1. Use the relaxed input amplitude $\tau_*$ in the deterministic comparison. The output at unmasked sites is bounded by $(1+\epsilon)\tau$. It suffices in this comparison that the indicated new centers have the stated prices, that the sites tested in the cubic estimate have all their pin amplitudes at most $\tau_*$ and that the unmasked amplitude bound holds. There is no lower bound needed on the probability of a given mark decision.
2. In (10) of that proof use $(\eta_0\tau)^2/2$ per type $F$ center. Such a site has no successful incident bit, so the small-pin hypothesis holds. In (11) a type $P$ center has a witnessing pin of amplitude at least $\tau_*/2$ and a link still witnesses at most six sites. In choosing the positive center cost $\eta$ require
$$
     3\eta<(\eta_0\tau)^2/2,\qquad
     3d\eta<\alpha(\tau_*/2)^2/24 .
$$
Use also the earlier smallness conditions with the corresponding smaller witnesses. The choice of $\eta$ precedes the isolation and taper choices. The first inequality leaves a positive uniform excess at each initial center in $S_W-\mathcal B_0$, since its original price is missing inside the box and the mark charge is at most $2d\eta$. Off the boxes the price is at most the original price there.
3. Use the preceding thinning in the distance and coverage estimates, replacing the old covering distance $d_0$ by one where appropriate. The shell repair, oscillation bounds and allocation to nearest neighbors are unchanged. In an artificial cut choose the initial cut distance beyond every new fixed test collar. A cut modifies no decision inside those collars. Elsewhere (3) and the small-pin bound apply at every displacement of size at most $r$. The relaxed deterministic inequality is therefore available after the cut.

In particular the energy reserve is still a fixed positive multiple of $|\Gamma|+|\Gamma'|+\sum_h |X_h|^2$ with the *true* stationary center. The new threshold constants can be very small.

For use in an expression with no output centers, multiply by a product of smooth factors of the squared amplitudes in (2) on a prescribed finite patch. Take a factor equal to one at weighted amplitude at most $\tau$ and zero at or above $(1+\epsilon)\tau$. This product is one in a genuine quiet patch, and on its nonzero set the above relaxed conditions hold after the fixed enlargements. All its derivatives of any fixed order cost at most a fixed polynomial in the patch size by the product rule. The output $F$ tests are omitted on this extension. The input tests are kept at their actual values. When those are nonsmooth one has to differentiate the integral at **fixed input links**. This argument does not give smoothness by differentiating an indicator.

These changes concern the normalized auxiliary kernel only. They give no assertion about a mass gap of that kernel or the cost of summing over long histories.
