# A cubic lower bound on the invariant state count times thermal rank

31 December 2026 · Conditional spectral obstruction · [Momentum cells](WILSON_SHIFT_CELLS.md) · [Invariant multiplicity](WILSON_INVARIANT_MULTIPLICITY.md) · [Upstream line estimate](wilson_swarm/results/continuum-20261231T171517757524Z.md) · [Checks](scripts/check_wilson_pair_multiplicity.py) · [Record](data/wilson_pair_multiplicity.json)

## 1. Statements and status

Use the defining $SU(2)$ family and an accepted hierarchy as in [the continuum bridge](WILSON_CONTINUUM_BRIDGE.md). The reference is the actual periodic Wilson four-cube of side $L=PD$ in ticks, $P$ in physical units, at its prescribed coefficient. Let $Q$ be the all-sector transfer in Perron units. Write
$$
 z(t)=\operatorname{Tr}Q^t,\qquad E_j=-D\log\lambda_j,\qquad
 p_j=\lambda_j^L/z(L).
$$
For $0<\eta<1$ let $r_\eta$ be the least number of states carrying at least $1-\eta$ of this probability, including multiplicities. Let $N_{\rm inv}(g)$ count states with $E_j<g$ in the subspace invariant under **all spatial translations, all three electric center flips and the cubic group including reflections**. Count the Perron vector. These are finite numbers for each positive $g$ and each finite lattice.

**Selected-phase obstruction.** If the selected physical mass $m$ satisfies $4m<g$, there are fixed $c,\eta>0$ such that
$$
                \boxed{r_\eta\,N_{\rm inv}(g)\ \ge\ cP^3}                 \tag{1}
$$
on every sufficiently large retained period and every sufficiently late full mesh there. In particular for any fixed $0<\theta<1$ the same conclusion, with a changed constant, holds with $r_\eta$ replaced by
$$
          R_\theta=
          \left(\frac{z(\theta L)}{z(L)^\theta}\right)^{1/(1-\theta)} .
                                                                         \tag{2}
$$
Indeed the probability below $\eta^{1/(1-\theta)}/R_\theta$ per state is at most $\eta$, by summing $p_j^\theta$. The clock in (2) may be interpreted spectrally. Thus $R_\theta N_{\rm inv}(g)=o(P^3)$ cofinally implies $m\ge g/4$. Bounded $z(\theta L)$ and $N_{\rm inv}(g)=o(P^3)$ suffice. Alternatively use the exact rank test if the discarded probabilities tend to zero.

**Phase-measure obstruction.** With only $z(L)\le M<\infty$ and $N_{\rm inv}(g)=o(P^3)$ on the same cofinal sequence, the character measure of the phases with mass at least $g/4$ is at least $1/M$. This weaker pressure input gives a conclusion about a set of constructed actors. It does not identify the originally selected point unless extra information is supplied. Section 7 gives the proof.

The mechanism in (1) is a family of order $P^6$ spatially separated two-word insertions. Spatial reflection gives their collective lower bound. Reflecting in the most displaced direction gives a uniform bound for the Gram operator. A thermal truncation then forces rank of order $P^6$ in a space with only order $P^3$ accessible momentum differences per initial state. All finite estimates use the Wilson law at the same coefficient. No estimate in this note proves the needed upper bound on the invariant count or thermal rank.

## 2. The actual mesh order and the local operator bound

Refer to the [pinned submission](https://github.com/yang-mills-group/YM/tree/55ba9fc36293b3f4d52c6b1f813169a0be76ee98/submissions/openai-20261028) at `55ba9fc36293b3f4d52c6b1f813169a0be76ee98`. Paths beginning `YM/` are relative to its `submission/` subdirectory.

There is a useful strengthening of [the mesh discussion in the bridge, §5](WILSON_CONTINUUM_BRIDGE.md#5-a-criterion-before-the-extraction-is-chosen). `Spec.Final.room.ordered` alone concerns a refined pair of sequences. But `checks/AcceptanceSpec.lean`, `Accepted.lattice.ordered`, gives
$$
          (\mathrm{Order.mk}\ \mathrm{Sequence.full}\ o.\mathrm{per})
                            .\mathrm{Ordered}\ C\ S .
$$
Consequently the previously proved [one-shift](WILSON_ONE_SHIFT.md) and [momentum-cell](WILSON_SHIFT_CELLS.md) implications using ordinary ordered limits work on the **full mesh** at each retained period of this accepted witness. In a test before extraction on one family supplied by `combined_acceptance` one may first choose just the successful periods. Any further refinement retains a subsequence of those periods. Acceptance restores the full mesh for the ordered tests. Thus the successful mesh sets at distinct periods can be disjoint. For a statement about a preassigned accepted hierarchy one must still use its retained periods. The two limits cannot be replaced by a simultaneous diagonal without error control.

For (1) one additional estimate is used. It is important that `F.room.copies.centered` in `YM/Cells/Packing.lean` is initially given only for the refined mesh. Here is how to use it on full meshes for the fixed smoothed words needed below.

Choose finitely many point words, with all coordinate projections distinct within each word and all times strictly positive. These are total by separated continuity and density of the strict word span. Fix a sufficiently deep level $m_0$ beyond the thresholds in `CellHyp.centered` for the finitely many label weights and bounded label norms, and put $r=1/D_{m_0}$. Take $r$ much smaller than the minimum internal coordinate separation. Shrink independent smearing balls about the points to radius less than $r/8$. Their centers can be taken on a fixed nested physical grid and any required finite list of signed orientations can be included. This choice works for approximating any one of the indicated words in reflected norm.

For an axial clock let $d=rD$ and $K=P/r$. The integer $d$ is odd on sufficiently fine meshes and $K$ is a multiple of four. For a single point insertion with fixed small support, let $B$ be its slab kernel padded symmetrically to width $d$ ticks. Half-tick padding uses positive spectral powers. In a cyclic product the free gaps are integral. The one-line estimate of [the worker, §6.1](wilson_swarm/results/continuum-20261231T171517757524Z.md) gives on refined tails
$$
              \operatorname{Tr}(B^*B)^{K/2}\le z(L)\,C_r^K .
$$
Indeed `YM/Cells/Certificate.lean` gives the chessboard inequality. Mark the $K$ cells of one axial line in the centered tiling, setting the other entries to one. `YM/Cells/Tiling.lean`, `copy_formula`, `hand` and `copy`, give alternating reflected conjugate copies, centers $d$ ticks apart. Each root test is bounded by `CellHyp.centered` at this fixed depth. The torus is cubic so all axial Perron normalizations agree.

Enlarge the slab to width $2d$ with a common center for the letter's whole smearing. The left and right extra free widths are nonnegative and sum to $d$. Schatten Hölder using $\|Q^s\|_{L/s}=z(L)^{s/L}$ and the triangle inequality for the smearing sum give, with $k=K/2$ and $B_f$ the new smoothed kernel,
$$
                    z(L)^{-1}\operatorname{Tr}(B_f^*B_f)^{k/2}
                              \le C_f^k .                               \tag{3}
$$
The absolute smearing weights have bounded sum. The same estimate applies to fixed reflected or translated templates.

At each sufficiently large retained **fixed** period, $k$ is finite. The left side of (3) is a single ordinary separated product of $k$ independently smeared letters. In the axial direction place their centers at $-P/2+(2j+1)r$ for $0\le j<k$, with the required alternating reflections. The supports and all stencils fit strictly inside the cell eventually. All centers are grid-compatible, and the spectator coordinates can be recentered. Thus the full-mesh limit exists by `Accepted.lattice.ordered` and must equal its refined-mesh limit. On late full meshes (3) holds with, for example, $2C_f$ in place of $C_f>0$. This argument extends just the needed fixed templates. It asserts no uniform full-mesh version of the entire `CellHyp`.

If a fixed number of these padded letters have disjoint axial slabs with positive remaining gaps, a normalized cyclic expectation stays bounded under complex shifts preserving the positive real gaps and total length. Indeed for a gap $s+it$ use $\|Q^{s+it}\|_{L/s}=z(L)^{s/L}$ on the positive spectrum. With (3) the reciprocal exponents sum to one. The resulting bound is independent of the imaginary shifts, the cutoff and $P$. Analyticity in the open gap domain follows from the spectral powers, or by finite spectral truncations and locally uniform convergence at each cutoff using the positive real gaps.

## 3. The separated pairs and the lower trace

The following argument works whenever the ordinary chamber has nonzero spectrum in $0<E<a_0$, which follows from $m<a_0$ by [the chamber inclusion](WILSON_CONTINUUM_BRIDGE.md#7-open-spectral-gaps-survive-selection-even-with-several-ground-states). Choose
$$
                       m<a_0,\qquad 2a_0<a<b<g/2 .
$$
Take a word combination $A$ of §2 whose continuum vector still detects this band after applying the spatial differences
$$
             G=\prod_{\ell=1}^3(1-U_\ell)^{16} A ,
$$
where $U_\ell$ translates one physical unit along axis $\ell$. Indeed the ordinary chamber spectral measures are the phase averages in [the cell proof, §5](WILSON_SHIFT_CELLS.md#5-why-almost-every-cell-carries-a-signal). In positive energy the planes $p_\ell\in 2\pi\mathbb Z$ have zero projection in each physical actor. To see this average over a small open Lorentz neighborhood. The boosted spatial momentum of each nonzero forward momentum is a submersion in the boost parameters locally, so the average measure on such a plane is zero. Strong continuity then gives zero at the identity as well. Density of the allowed words proves the assertion. In particular for fixed even physical delays $t\ge0$,
$$
       c_G(t)=\langle [G],e^{-tH}[G]\rangle\ge c_0 e^{-a_0t},
                        \qquad c_0>0.                                  \tag{4}
$$

Use a spatial reflection $\Theta_1$ in coordinate one and write $\Theta_0$ for time reflection, including conjugation and labels. Choose a physical integer grid of centers $x$ with $P/8\le x_1\le P/4$ and unrestricted other two coordinates modulo $P$. Denote the grid by $X$, of size comparable to $P^3$. Let $\bar x$ reflect the center. For $x,x'\in X$ form
$$
      F_{xy}=(\tau_x G)(\tau_y\Theta_1 G),\qquad y=\bar x'.
$$
Give these products a common padded time width $wD$ ticks and write the same symbol for the kernel in those units. For integer $t$ let
$$
  A_{xy}(t)=\sum_{ij} p_j\,\lambda_j^{-2wD}|(F_{xy})_{ij}|^2
                          e^{-t(E_i-E_j)} .
$$
These quantities are nonnegative. Writing $L_x=(\Theta_0\tau_{t/2}\tau_x G)(\tau_{t/2}\tau_x G)$, where $t/2$ translates time, one has $A_{x\bar x'}(t)=\mathbb E[L_x\Theta_1 L_{x'}]$ for even $t$. Coordinate reflections commute, and original time displacement commutes with $\Theta_1$. Spatial reflection positivity applied to $\sum_x L_x$ and the constant gives
$$
   \sum_{x,x'\in X} A_{x\bar x'}(t)
                 \ge |X|^2\,|\mathbb E L_0|^2 .
$$
Thus at every fixed even $t$ the total on late meshes is at least $c_1 e^{-2a_0t}P^6$, with $c_1>0$ independent of $t$ by (4).

Here and below the following uniform bound on **two groups** is useful. For two fixed compact patterns separated far in one spatial direction, each with separated four-points internally, their expectation is bounded independently of the other displacement coordinates. Cut in the separating direction. The positive free weights between the two slab matrices are bounded by their endpoint sum with first or second gap one physical unit. Use $2|X_{ij}Y_{ji}|\le |X_{ij}|^2+|Y_{ji}|^2$. Each resulting autocorrelation has fixed compact shape after recentering, so ordinary ordered convergence bounds it. This is the unprojected two-slab estimate of [one shift, §4](WILSON_ONE_SHIFT.md#4-a-distant-correlation-from-fixed-measurements). In particular $A_{xy}(0)\le C$ uniformly, and $A_{xy}(t)\le C_t$ for each fixed $t$.

Choose $t$ sufficiently large that $C e^{-at} P^6$ times the fixed grid-count constant is less than one eighth of the lower trace. After fixing $t$, remove pairs whose centers have circular distance less than $\epsilon P$ in either remaining coordinate. There are $O(\epsilon P^6+P^5)$ discarded pairs, so choosing $\epsilon$ small retains at least three quarters of the lower trace. Partition both center sets into a fixed number of boxes of diameter much smaller than $\epsilon P$. Work separately with each occupied pair of boxes. In each direction there is a reflection plane and its opposite seam with all first centers on one side and all second centers on the other, at clearance $\gtrsim\epsilon P$ including the fixed patterns. One can put the seams at the midpoints of the two circular arcs between box centers, rounding to site planes.


## 4. Uniform Gram bound on each box pair

Use the vectors
$$
             v_{xy}(i,j)=\sqrt{p_j}\lambda_j^{-wD}(F_{xy})_{ij}
$$
in the Hilbert space of matrix entries. Their Gram entries are ordinary time-reflected products. In a fixed box pair put
$$
       R=\max(\|x-u\|_{\rm circ,\infty},\ \|y-v\|_{\rm circ,\infty}).
$$
We claim
$$
             |\langle v_{xy},v_{uv}\rangle|\le C_\epsilon(1+R)^{-8}.
                                                                         \tag{5}
$$
For bounded $R$ this follows from the diagonal bound. Otherwise take a maximizing axis $b$, and suppose the displacement $x_b-u_b$ attains $R$. Denote the reflected pair of first-box marks in the Gram entry by $M=(\Theta_0 G_x)G_u$ and the second-box pair by $N$, with $G_x=\tau_x G$. By Cauchy–Schwarz in spatial reflection $\theta$ through the chosen plane in this direction,
$$
        |\mathbb E(MN)|^2\le
               \mathbb E(M\theta M)\,\mathbb E(N\theta N).
$$
Both factors are bounded even when the second pair coincides in its $b$ projection. For example $\mathbb E(N\theta N)$ is the ordinary time Gram entry of two products, each product being a single second-box mark and its own spatial reflection. The diagonal norms are bounded by the two-group estimate since the marks are far from the seams. This uses commutation with $\Theta_0$.

For the first factor, its **four** patterns have pairwise $b$ separations at least $c_\epsilon R$ for a fixed $c_\epsilon>0$. Indeed the original two have separation $R$, the mirrors have the same separation, and cross-plane distances are controlled by the seam clearances. Expand all differences except the sixteenth difference in direction $b$ on one of these four marks. In each expanded monomial the internal projected letter centers have the fixed separation arranged in §2. Moving that one pattern as a whole by a complex displacement in physical units changes its two exterior gaps with opposite signs. For sufficiently large $R$ the discs of radius $c_\epsilon R/8$ about all displacements in $[0,16]$ preserve the required real gaps, reducing $c_\epsilon$ if necessary. Reversed differences use $[-16,0]$. The bound of §2 and Cauchy's derivative estimate bound the sixteenth derivative by $C_\epsilon R^{-16}$. Integrating that derivative over sixteen unit intervals gives the same order for the difference. It follows that $\mathbb E(M\theta M)=O_\epsilon(R^{-16})$. If the maximizing displacement is in the other box, interchange the roles. This proves (5).

Row sums in (5) are bounded by a constant, since the grid of pairs has dimension six. Hence on each box pair the Gram operator has norm bounded independently of $P,D$. For every finite-rank orthogonal projection $\mathcal P$ on the matrix-entry Hilbert space, summing over the fixed number of boxes gives
$$
          \sum_{\rm retained\ pairs}\|\mathcal P v_{xy}\|^2
                                 \le C'_\epsilon\operatorname{rank}\mathcal P.
                                                                         \tag{6}
$$
Here “retained pairs” means the spatial center pairs left after the geometric restriction.

## 5. Thermal truncation and momentum resolution

For each fixed $t$ and all center pairs the second moment of the diagonal column weight
$$
       X_j(t)=\lambda_j^{-2wD}\sum_i |(F_{xy})_{ij}|^2 e^{-t(E_i-E_j)}
$$
is bounded uniformly in $P,D,x,y$. Indeed with $B=F_{xy}^*Q^{tD}F_{xy}$ and $d=(2w+t)D$, keeping the diagonal in the sum of squares gives
$$
 \sum_j p_j X_j(t)^2
     \le z(L)^{-1}\operatorname{Tr}(B Q^D B Q^{L-2d-D}) .
$$
The right side is two groups at $x,y$ with four separated copies within each group, independently smeared. Use the two-group bound in §3. Thus discarding columns of total thermal probability at most $2\eta$ costs at most $C_t\sqrt{2\eta}$ per center pair at lag $t$.

Choose $\eta$ small enough that this loses at most one eighth of the lower trace in §3. If $r_\eta\ge P^3$ then (1) is immediate. Otherwise take the $r_\eta$ largest probabilities and remove any of them below $\eta/r_\eta$. The remaining set $J_0$ loses total probability at most $2\eta$ and satisfies
$$
             E_j\le P^{-1}\log(P^3/\eta)=o(1),\qquad j\in J_0 .
$$
For these columns the multiplier $e^{-t(E_i-E_j)}$ is at most two eventually. The part where $E_i-E_j\ge a$ costs at most $e^{-at} A_{xy}(0)$ per pair, already covered by the choice of $t$. It follows that the sum of squared **untilted** norms restricted to $j\in J_0$ and $E_i\le b$ is at least $c_2P^6$ on the retained pairs.

We can further restrict to a fixed bounded physical range of momentum differences. For each spatial axis $l$, translating both centers by one tick, subtracting and multiplying by $D$ multiplies the matrix entry by
$$
             D(e^{i k_l/D}-1),\qquad
        k=\tfrac{2\pi}{P}(m_i-m_j)_{\rm principal}.
$$
Here $m_j$ are the translation labels in a simultaneous eigenbasis. The squared norm of this translated difference vector is uniformly bounded. To see this, shift the underlying smooth tests, telescope the difference of the two groups and use the two-group bound for the resulting diagonal norms. Inside each group the rescaled test differences converge in the smooth topology on fixed compact supports, so the compact-uniform argument of [the cell proof, §4](WILSON_SHIFT_CELLS.md#4-true-momentum-cells-through-fourier-inversion) applies to the short endpoint pairs. Since $|D(e^{ik_l/D}-1)|\ge2|k_l|/\pi$ on the principal zone, the total loss at $\|k\|_\infty>B$ is $O(P^6/B^2)$. Fix $B$ sufficiently large. By (6) the projection to
$$
             j\in J_0,\qquad E_i\le b,\qquad \|k\|_\infty\le B
$$
has rank at least $c_3P^6$.

## 6. The genuine finite Wilson multiplicity comparison

For each of the at most $r_\eta$ columns there are at most $C_B P^3$ possible terminal momentum labels. The [finite invariant multiplicity theorem](WILSON_INVARIANT_MULTIPLICITY.md#1-a-finite-symmetry-estimate) gives, for $2b<g$ on late meshes, a uniform bound on the number of terminal states per label,
$$
                   N_{\chi}(E_i\le b)\le C_{b,g}N_{\rm inv}(g).
$$
To check the conventions, perform the Perron transform to the reversible stationary Markov operator. Its linear energies are $D(1-e^{-E_i/D})\le E_i$. Use any threshold $g'$ strictly between $2b$ and $g$ in the linear estimate. Linear energy below $g'$ implies logarithmic energy below $g$ for large $D$. The symmetry group contains the translations with index at most $384$ on the gauge quotient. The finite estimate follows by taking the positive square root of the pointwise matrix of inner products over the symmetry cosets. Its entries are invariant, their summed squared norm for $n$ orthonormal states is $n$, at most $384$ of this weight lies along any one invariant vector, and their summed linear energy is at most $2bn$. Thus one may take $C_{b,g}=384/(1-2b/g')$. This use of invariant multiplicity is independent of the continuum assumptions.

The projection rank is consequently at most $C_B C_{b,g} P^3 r_\eta N_{\rm inv}(g)$. Comparison with §5 gives (1). For instance, a cofinal bound
$$
   \log z(\theta L)\le \gamma\log P+O(1),\qquad
   N_{\rm inv}(g)=O(P^\nu),\qquad
                   \gamma/(1-\theta)+\nu<3
$$
suffices for the selected mass $m\ge g/4$. An affine contribution from normalization cancels in (2). The simultaneous upper bounds are assumptions here.


## 7. A result using only the reference clock

Suppose on cofinal indices $z(L)\le M$ and $N_{\rm inv}(g)=o(P^3)$. Take a sequence of these indices tending through the ordered tails. If using a diagonal, impose the first successively many ordinary convergence and §2 bounds on countable fixed dense lists, taking sufficiently late meshes separately at each chosen period. We explain how to recover a physical phase measure from the **Perron column** without assuming it coincides with the original mixture.

For positive words $A,B$ with fixed independent smooth smearings let $F_A,F_B$ be their slab operators and $\varphi$ the normalized Perron vector. Write
$$
                       K_0(A,B)=\langle F_A\varphi,F_B\varphi\rangle .
$$
The widths can be padded at the far end since $Q\varphi=\varphi$. The ordinary finite time Gram form dominates $K_0/z(L)$ by retaining the Perron column. On a countable dense span take a subsequential limit. In the ordinary chamber $\mathcal H$ it has the form
$$
                      K(A,B)=\langle[A],T[B]\rangle,\qquad 0\le T\le MI .
$$
Moreover $K(1,1)=1$. To justify extending the convergence to the fixed tests used below, use a countable dense family of smooth product tests on each rational support box with positive margins, and dense coefficients in each finite-dimensional label space. Include all rational time translations that preserve the margins and the fixed spatial differences. Ordinary Gram convergence on their differences and $K_0\le M K_{\rm ord}$ extend convergence by Cauchy–Schwarz. Equivalently one can take a subnet in the product of the compact bounds for all fixed tests, directed by finite lists of required ordered tolerances.

The operator $T$ commutes with positive time evolution and with every bounded slab placement of the unselected spread. For time, move a free interval across the inner product using self-adjointness of $Q$. For a slab $W$ of width $d$ the finite identity is
$$
           K_0(A,W\,\tau_d B)=K_0((\tau_d\Theta_0 W)\,\tau_d A,B).
$$
This follows by cutting and taking the adjoint. Use integer widths first, or nested grid widths, with strict margins. Pass to the limit for independently smeared words, then approximate point locations in the continuum pairing. On each side the new concatenated words are separated because of the margins. By `Spread.reads` and `adjoints` the resulting identity on the dense word span gives commutation. Grid widths extend to arbitrary widths by continuity on words with strict margins and the identity of the two matrix elements. This argument uses only convergence of the Gram entries of concatenated words. No operator-norm convergence of cutoff placements is asserted.

Write $\mathcal D$ for the ordinary ground space and $\Omega$ for its unit empty word. The restriction $T_0$ commutes with the compressed slab algebra $\mathcal A$ on $\mathcal D$ since $T$ commutes with the ground projection. Therefore
$$
           X\longmapsto \langle\Omega,T_0 X\Omega\rangle
$$
is a state on $\mathcal A$ dominated by $M$ times the ordinary vacuum state. Indeed for $X\ge0$ move $X^{1/2}$ to the two sides and use $0\le T_0\le M$. The character resolution of `YM/Phase/Mixture.lean` is compact and bijective onto the characters, with continuous evaluations. By the abelian representation theorem the new state gives a probability $\nu\le M\varpi$ on that same space, where $\varpi$ is the original phase measure. Applying the state to compressed reflected concatenations as in [the bridge, §7](WILSON_CONTINUUM_BRIDGE.md#7-open-spectral-gaps-survive-selection-even-with-several-ground-states) gives
$$
              K(A,\tau_t A)
              =\int S_\xi((\Theta_0 A)\tau_t A)\,d\nu(\xi).
$$

If a set of positive $\nu$ measure had mass below $g/4$, some $a_0<g/4$ and a single word combination $G$ as in §3 would have positive integrated energy weight in $(0,a_0)$. Use a countable dense set of the differenced probes, the null-plane argument and time spectral calculus. This gives (4) with the Perron limit in place of the ordinary expectation. At finite cutoff the Perron-column law is reflection positive in axis one: extend the same cube to arbitrarily long time at the same spatial width and coefficient, use finite spatial reflection positivity there, then send the time length to infinity at fixed cutoff. Perron simplicity and trace-class convergence give precisely the Perron expectation on every finite set of marks. The axial positivity follows by the ordinary Wilson spatial transfer on each rectangle.

Consequently the lower trace proof of §3 applies to just $j=0$. The upper bounds for those individual diagonal pairings, including at fixed delay, and the entire Gram operator bound (6) hold by domination by $M$ times the original ones. The derivative bound has the same domination. There is no column truncation to perform. The rank argument now gives $N_{\rm inv}(g)\ge cP^3$ on this subsequence, a contradiction. Thus $\nu$ is supported up to null sets on characters with mass at least $g/4$. The condition is measurable by testing a countable dense set of words against continuous heat filters in the complementary open interval. Its original measure is at least $1/M$.

For this last conclusion the actors of the accepted source are used, with `EveryPhase.reaches` and the all-actor axioms in `SourceConclusions`. These supply vacuum uniqueness for each physical actor. In particular a zero-energy vector is translation invariant by the forward cone. None of these actors can consist only of the vacuum line. Otherwise its chamber would have dimension one. Slab concatenation in time order would then factor all words at distinct times into one-point functions. By continuity all separated words would factor. Each label modulo the all-spectator null space would be a multiple of the identity. By `Selection.Certificate.retains` the same would hold in the selected theory, contradicting the accepted nonzero packet. This conclusion on the existing actors requires no assertion here that every additional acceptance clause can be repackaged at a different selected point.

## 8. What is supplied and what remains open

* The finite Wilson transfer, the count comparison in §6 and the thermal probability inequalities are finite results. The local word bounds in §§2–5 use the actual construction inputs. The issue of full versus refined meshes is addressed explicitly in §2.
* `YM/Cells/Corrected.lean` defines `RankWidths` by trials detecting finite-weight field columns, and `checks/AcceptanceSpec.lean` specifies `OperatorContent` via the Maxwell label spaces. These ranks concern local fields at a fixed degree. They give no upper bound in this argument on the number of orthogonal many-body states below a given energy in the translation-invariant sector. `CellHyp.centered` controls a normalized insertion test, whose constant insertion has value one regardless of the unnormalized trace.
* `YM/RG/History.lean` gives a partition identity at the actual coefficient. It does not estimate the difference of vacuum energies on the two clocks of (2). The comparison here found no applicable bound on $r_\eta$, $R_\theta$, $z(L)$ or $N_{\rm inv}(g)$ of the required size in the acceptance fields. The premise of a simultaneous small upper bound remains open.
* For a sufficient test before selecting the accepted hierarchy, it is enough to have $R_\theta N_{\rm inv}(g)=o(P^3)$ at arbitrarily large raw periods and arbitrarily late raw mesh indices there, with the vanishing factor bounded by a function of period tending to zero. Choose those periods first on the family supplied by the accepted construction. Section 2 then preserves the needed mesh quantifier.

~~~sh
python3 -B -W error scripts/check_wilson_pair_multiplicity.py | diff -u data/wilson_pair_multiplicity.json -
~~~

The finite checks cover rank truncation, scalar bounds, box counts and the powers used in the Gram estimate. They do not test a numerical Wilson pressure, multiplicity or physical mass.
