# One Euclidean time step on the actual Wilson family

31 December 2026 · Mathematical implication and source audit · [Coupled corners](WILSON_COUPLED_CORNERS.md) · [Separated tests](WILSON_CONTINUUM_ADVANCE.md) · [Reproducible checks](scripts/check_wilson_continuum_bridge.py) · [Record](data/wilson_continuum_bridge.json)

The selected phase admits a shorter proof of the spectral implication. The upstream construction embeds its physical space isometrically in a chamber built from **all** separated Euclidean words. One unit of Euclidean time on the original mixture suffices. It forces the algebra acting on the mixture's ground space to be scalar, so the same estimate holds in the selected chamber. The embedding then gives a bound for the actual physical projection-valued measure. This avoids a further boundary-value argument and any new assumption about density of continued field words.

The remaining quantitative premise is open. Section 5 gives a precise way to impose it before choosing an extraction. A separate success subsequence at each period can fail to survive that choice.

## 1. The theorem on a fixed extraction

Use the upstream defining $SU(2)$ family $C$ with a final hierarchy $S$ and its `Spec.Final` witness $F$ on a retained mesh and period order. Use the `EveryPhase.Almanac` for this same $F$. The precise source dependencies are below. Write $i,p$ for the actual mesh and period indices, $D_i$ for the denominator, $P_p$ for the physical period, $L=P_pD_i$ and $b_{ip}=C.\mathrm{beta}(i,p)$. Hold $b_{ip}$ fixed throughout every auxiliary finite calculation at this pair. Put
$$
 Q=T/\ell,\quad z=\operatorname{Tr}Q^L,\quad
 \varepsilon=1-1/z,\quad \lambda=\sup\sigma(Q|_{\Omega_0^\perp}),
$$
where $T$ is the ordinary all-sector transfer at spatial side $L$, $\ell$ its Perron root and $\Omega_0$ its normalized Perron vector.

Suppose some $r>0$ and $\eta_p\to0$ satisfy the following condition at arbitrarily large **retained** periods, each with arbitrarily late **retained** meshes
$$
                \lambda^{D_i}\le e^{-r},\qquad \varepsilon\le\eta_p.       \tag{1}
$$
Then on the selected `F.action`, with time generator $H$ and vacuum $\Omega$,
$$
                 {\bf1}_{[0,r)}(H)=|\Omega\rangle\langle\Omega| .          \tag{2}
$$
The conclusion also holds for every actor of the same almanac. In the positive-energy relativistic representation the nonzero joint spectrum has invariant mass at least $r$. Indeed Lorentz covariance would move a timelike momentum of smaller mass to its rest frame and a nonzero null momentum to arbitrarily small positive energy. For an accepted construction the selected space has a nonzero excitation by the packet result of §2.

In particular, take the following finite score using any or all rows $(a,B,g)$ of [coupled corners, equation (1)](WILSON_COUPLED_CORNERS.md#1-result)
$$
 R_{ip}=\max\left(\{0\}\cup
 \left\{\frac{D_i}{N}\left(g+\log\frac a{u_{ip}(N)}\right):
 \begin{array}{l}
 N\ \text{even},\ N\ge8192,\ BN\le P_pD_i,\\
 u_{ip}(N)=U_N(2N,2N,2N;b_{ip})\le a
 \end{array}\right\}\right).                                         \tag{3}
$$
Use $+\infty$ for zero defect. A score at least $r$ gives (1) with $\eta_p=e^{-rP_p}$ by applying the finite estimate at $t=L$, $c=(L,L,L)$. Thus (2) holds up to $\limsup_p\limsup_i R_{ip}$ along this extraction, by using all smaller positive rates. A sufficient test at the first row is
$$
 16\log Z_{b_{ip}}(N)-\log Z_{b_{ip}}(2N)\le .24729,\qquad
 8192\le N\le K D_i,\quad N\text{ even},                              \tag{4}
$$
for a fixed $K>0$, with the same quantifiers. It gives $r=.017/K$ since $P_p\ge3962 K$ eventually. Equations (3)–(4) use the finite theorem as a premise. The proof of (1) to (2) is independent of that theorem.

## 2. What the local source supplies

The checked-out [upstream tree](https://github.com/yang-mills-group/YM/tree/55ba9fc36293b3f4d52c6b1f813169a0be76ee98/submissions/openai-20261028/submission) has revision `55ba9fc36293b3f4d52c6b1f813169a0be76ee98`. Paths beginning with `YM/` below refer to that submission.

* `ConcreteSU2.lean` gives `YangMills.su2Simple`. Its `GaugeGroup.core` in `WilsonBridge.lean` is the determinant-one subgroup of $U(2)$ in `YM/Next/FOUNDATIONS/SU2.lean`. The quaternion units can be sent to $-i\sigma_j$ for the three Pauli matrices. The multiplication table agrees, and the matrices $x_0 I-i\sum_j x_j\sigma_j$ with $\sum_{j=0}^3x_j^2=1$ exhaust $SU(2)$, by orthonormality of the columns and determinant one. This continuous group isomorphism preserves Haar probability and sends the scalar part to half the trace.
* `YM/Gauge/MatrixGroup.lean` gives `price` equal to $1-\operatorname{ReTr}(U)/2$. `YM/Wilson/Law.lean` uses $e^{-b\sum\mathrm{price}}$ and product Haar probability, one positive-axis face per site and axis pair. This changes the half-trace partition by $e^{-6bL^4}$ on a cube. The multiplier cancels in (4), in normalized expectations and in $Q$. `YM/Source/Construction.lean` and `YM/Extraction/LatticeFamily.lean` give these expectations for the literal registered cylinders.
* [`constructed_packet`](external/yang_mills/EnergyWindow.lean) specializes to this group. Given any positive **blocking penalty**, it supplies one family $C$ for which every input `Extraction.Order` has a refinement with a final witness, acceptance and `ExcitedPhase` on that same witness. The latter supplies an almanac, local nontriviality and a nonzero selected packet supported on some bounded interval $(\delta,E_*]$, $\delta>0$. Its energy bound can depend on the extraction. The construction and packet are recorded in the [construction verification](data/yang_mills_external_verification.json) and [excitation verification](data/yang_mills_external_excitation_verification.json).
* `C.beta i p` is `C.path.β i p i`. `F.room.cutoff.wilson` gives `History.Selected` in `YM/RG/History.lean`, including its band, endpoint and running conditions. `YM/Lattice/Scale.lean` has side $P_pD_i$, $P_p$ a strictly increasing multiple-of-four sequence and $D_i$ a product of odd blocks at least three. In particular the auxiliary $N$ in (3) must have its own parity. `Calendar.hatBeta` and `Selected.running` imply
$$
 b_{ip}=\bar b+s\log D_i+o(\log D_i)\quad\text{uniformly in }p,
 \qquad s=\frac{11}{3\pi^2}.                                         \tag{5}
$$
Indeed `YM/Gauge/Colors.lean` normalizes colors by $-\operatorname{ReTr}(XY)/2$. In the orthonormal basis $-i\sigma_j$ the adjoint generators are twice the cross-product matrices and each squared generator has trace $-8$. The averaged negative trace is $8$ and the slope is $11\cdot8/(24\pi^2)$. The band and positive intercept ensure $b_{ip}>0$. The blocking penalty in the existential theorem is a different parameter. Formula (5) alone allows $p$ dependence and large absolute errors. It does not license substitution of a rounded one-loop value in (3).

These claims use the upstream results and the recorded adapter checks. This note gives a mathematical specialization and a new implication. No fresh Lean build or formal composition of the implication is claimed.

## 3. One-time inequality from separated tests

For clarity, the needed finite cutting rules follow directly from the law in §2. Index kernels by the lower slice first. Let $M$ be multiplication by the exponential of half the spatial action in half-trace convention, $P$ the average of spatial gauge transformations, and $K$ the product over spatial links of
$$
                  k(u,v)=\exp\big(b\,\operatorname{ReTr}(uv^*)/2\big).
$$
Integrating the temporal links gives $T=MPKPM$. Here $P$ commutes with $K$ by simultaneous gauge invariance and $P^2=P$. The Taylor series in the real quaternion inner product gives positive kernels term by term, since each power is a tensor Gram kernel. The integrated diagonal is finite and the operator is trace class, for example by summing the traces of these positive finite-rank terms. Its continuous strictly positive kernel gives a simple leading eigenvalue. Integrating intermediate slices concatenates kernels, splitting the spatial action equally at each cut. Reflection about a time slice reverses temporal links and interchanges endpoints, so the reflected complex-conjugate insertion gives the adjoint. No spatial center projection is made.

Take any finite linear combination $A$ of positive-time words. First smear each letter independently by a smooth compactly supported function in a small four-ball, using disjoint closed supports within each word, all inside $0<t<h$ for a common integer $h$. The empty word is allowed. For large $D=D_i$ the stencils lie strictly inside the slab by `Family.localO`. They are continuous and bounded at each finite mesh by compactness. `Family.translation`, `reality` and `rotated` give the exact reflected labels of `YM/Euclid/Words.lean` once the finitely many reference levels fit. Spatial supports may overlap across copies.

Let $J$ be the slab kernel of this smeared observable in Perron units, $w=hD$, $a=z^{-1}\operatorname{Tr}(Q^{L-w}J)$ and $V=J-aQ^w$. For $t=0,D$ put
$$
 B_t=V^*Q^tV,\qquad C_t=z^{-1}\operatorname{Tr}(B_tQ^{L-2w-t}),
 \qquad d=2w+D,\qquad
 M_4=z^{-1}\operatorname{Tr}(B_D Q^D B_D Q^{L-2d-D}).
$$
Use $P_p$ sufficiently large for all gaps and supports. In a transfer eigenbasis write $q_0=1$, $p_j=q_j^L/z$. For $q_j>0$ let $r_j=q_j^{-d}(B_D)_{jj}$. Positivity gives
$$
 C_D=\sum_j p_jr_j,\qquad \sum_jp_jr_j^2\le M_4,\qquad
 Y=\sum_{j>0}p_jr_j\le\sqrt{\varepsilon M_4}.
$$
The second inequality retains the diagonal terms of a sum of nonnegative multiples of $|(B_D)_{ij}|^2$. Zero eigenvalues carry no thermal weight. Write $X=p_0|V_{00}|^2$. Centering gives
$$
 p_0X=\left|\sum_{j>0,\ q_j>0}p_jq_j^{-w}V_{jj}\right|^2
 \le\varepsilon Y.
$$
The last step keeps the diagonal contribution inside $r_j$. The remaining part of the Perron column is bounded by $\lambda^D C_0$. Consequently
$$
           0\le C_D\le\lambda^D C_0+
                              \sqrt{\varepsilon M_4}/(1-\varepsilon).       \tag{6}
$$

The four copies in $M_4$ occupy windows
$$
 (-h,0),\quad(1,h+1),\quad(h+2,2h+2),\quad(2h+3,3h+3).
$$
Within each term of the expansion every letter of every copy has an independent integration variable, including letters at the same spatial location before smearing. The weight for $k$ letters is $D^{-4k}$. Centering removes whole words and introduces powers of $a,\overline a$. Thus every term, including those in $a,C_0,C_D$, is an ordinary separated test or a product of their values. `YM/Euclid/Test.lean` uses `conf` of distinct four-points, with no requirement on coordinate ties. All fixed tests fit strictly inside the fundamental cell eventually. By `F.room.ordered.reads` in `YM/Extraction/Limits.lean` these quantities have finite ordered limits. In particular $M_4$ is bounded in the required tails. There is no need for a pointwise four-copy estimate, nor for a uniform bound in the mollifier radius.

At arbitrarily large retained periods choose arbitrarily late retained meshes as in (1). The finitely many ordered limits may be imposed to any precision simultaneously. Pass (6) to the limit, then shrink the mollifiers **in the continuum** using `F.room.kernel.smooth`. For each finite combination $A$ of `Future` words one obtains
$$
 0\le S((\Theta A)\tau_1 A)-|S(A)|^2
       \le e^{-r}\big(S((\Theta A)A)-|S(A)|^2\big).                       \tag{7}
$$
This includes distinct four-points at the same positive time. The use of independent smearing here follows [the separated-test argument](WILSON_CONTINUUM_ADVANCE.md#3-the-four-occurrences-are-independent-tests). The implication uses neither `Seed.generic` nor `Seed.copies` directly. The upstream proofs of its inputs can use both.


## 4. Transfer to the selected physical Hilbert space

Use the **unselected** chamber $V=F.\alpha.\mathrm{room}$ in `YM/Phase/Mixture.lean`. The word vectors span densely by `Gram.whole` in `YM/Hilbert/Kolmogorov.lean` and the definition of `Schwinger` in `YM/OS/Schwinger.lean`. The normalized empty word $\omega$ is fixed by time evolution. By `Chamber.atBirth` in `YM/OS/Dynamics.lean` the two sides of (7) are precisely the quadratic forms of $E(1)$ and $e^{-r}I$ on the centered vectors. These are dense in $\omega^\perp$ by projecting the dense span. Boundedness yields
$$
              \langle v,E(1)v\rangle\le e^{-r}\|v\|^2
                         \qquad(v\perp\omega).                            \tag{8}
$$

Any vector fixed by all $E(t)$ has centered part fixed by $E(1)$, hence zero by (8). Thus $V.D=\mathbb C\omega$. Every compressed `Spread.atom` on this ground space is scalar. For a slab word $w$, `Spread.insertValue` identifies the scalar as $S(w)$. A unital complex character sends that scalar to itself. For *any* distinct word translate it into a slab by `Resolution.place_exists`, then apply `F.phase.phase.chosen`, i.e. `Resolution.receives`, and translation invariance of $S$. It follows that
$$
           (F.\alpha.\mathrm{ensemble}\ \xi)(w)=S(w)
              \quad\text{for every phase }\xi\text{ and distinct }w .
$$
This step requires no measure-support argument. Every phase chamber therefore satisfies (8) by the identical dense Gram computation.

Now take an almanac $\mathcal L$ from `YM/EveryPhase/Pack.lean`. Its `links` are `Attachment` in `YM/Next/BOUNDARY/Core.lean`. By `Intervenes.scale` and `start` in `YM/Fields/Spectrum.lean` the map $J_\xi$ from the physical actor into the corresponding chamber is an isometry sending vacuum to empty word. Surjectivity is unnecessary. `YM/EveryPhase/Projection.lean` gives `bHeat` equal to $J_\xi^* E_\xi(t)J_\xi$ and `bHeat_pair` identifies its quadratic form with the Boltzmann integral for the actor's actual momentum PVM. Hence for every physical $x\perp\Omega_\xi$,
$$
      \int e^{-p^0}\,d\mu_x(p)=
      \langle J_\xi x,E_\xi(1)J_\xi x\rangle
                       \le e^{-r}\|x\|^2 .                                \tag{9}
$$
This is precisely [`ExternalHeatGap.HeatContraction`](external/yang_mills/HeatGap.lean) at time one. For any $0<h<r$, a vector in the energy range $[0,h]$ orthogonal to the vacuum violates (9) unless zero, since its integral is at least $e^{-h}\|x\|^2$. The vacuum has energy zero. Increasing $h$ to $r$ proves (2), including simplicity at zero. The almanac's `baseR` identifies the selected actor with `F.action` itself. In particular any nonzero packet from §2 gives $r\le E_*$.

## 5. A criterion before the extraction is chosen

Fix one raw $C$ supplied by `constructed_packet`. By `YM/Extraction/Orders.lean` an input order uses one increasing sequence of mesh indices common to **all** periods, and a separate increasing sequence of period indices. Refinement takes subsequences of the two independently.

For fixed $r>0$ put $G_p=\{i:R_{ip}\ge r\}$ on the raw family. The following three tests are equivalent.

1. Some input order has, on **every** refinement, arbitrarily large periods with arbitrarily late successful meshes.
2. There are infinitely many distinct periods $p_1,p_2,\ldots$ such that every finite intersection of their $G_{p_j}$ is unbounded.
3. There are probability laws $\nu_n$ on raw mesh indices with $\nu_n([0,m])\to0$ for every fixed $m$, and
$$
                \limsup_{p\to\infty}\liminf_{n\to\infty}\nu_n(G_p)>0.       \tag{10}
$$

For 1 to 2, thin the input mesh sequence diagonally so each period indicator is eventually constant. By 1 infinitely many retained periods have eventual value one. For 2 to 1, arrange the periods increasingly and choose $i_k$ strictly increasing from the intersection of the first $k$ success sets. Each period succeeds eventually and refinements preserve this. Point masses at $i_k$ also give 3.

For 3 to 2, map a mesh $i$ to the binary vector $(\mathbf1_{G_p}(i))_{p\ge0}$. Pass to a weak limit of a subsequence of the pushforwards on the compact metric product $\{0,1\}^{\mathbb N}$. For some $c>0$ the limit assigns probability at least $c$ to having a one at each of infinitely many individual coordinates, by (10) and continuity of each coordinate. The event of infinitely many ones has probability at least $c$ by taking the decreasing intersection of unions over tails of this coordinate list. The limit is supported on the intersection of the closures of all mesh tails, since mass on any finite initial interval vanishes. A vector there with infinitely many ones gives 2 by its finite-coordinate neighborhoods.

Each test therefore suffices to select an accepted nontrivial theory with (2). For example, a common positive lower asymptotic density of successful meshes at infinitely many periods suffices. A positive lower bound uniform over those periods matters. Taking $G_p=\{i\ge1:v_2(i)=p\}$ gives positive density $2^{-p-1}$ at every period and raw iterated upper success indicator one, yet no two periods share a successful mesh. This example concerns extraction logic only. For an *already retained* hierarchy the sparse test of §1 still suffices.

A consequence in the other direction is a necessary bound on any proposed proof using (4). Define $T(b)$ to be the least even $N\ge8192$ meeting its pressure inequality at coefficient $b$, with $T(b)=+\infty$ if no such $N$ exists. For every raw family as above and every escaping sequence of mesh laws,
$$
       \lim_{\kappa\downarrow0}\limsup_{p\to\infty}\liminf_{n\to\infty}
             \nu_n\{i:T(b_{ip})\le\kappa D_i\}=0 .                          \tag{11}
$$
To prove this, suppose the limit were positive. Choose a fixed $c>0$, $\kappa_j\downarrow0$ and increasing $p_j$ such that $P_{p_j}\ge3962\kappa_j$ and each corresponding event has lower limiting probability at least $c$. Apply the same binary-vector proof to these events indexed by $j$. This produces one mesh sequence and an infinite subsequence of these periods, each eventually successful at its own $\kappa_j$. Every refinement retains those eventual estimates at its retained periods. Section 1 would give arbitrarily large rates in **one** accepted theory, contradicting its finite $E_*$. This proves (11) without comparing packet bounds across different extractions.

For example, (5) and (11) imply the one-variable obstruction
$$
               \limsup_{b\to\infty}\frac{\log T(b)}{b}\ge \frac{3\pi^2}{11}.
$$
A strictly smaller limsup would give $T(b_{ip})/D_i\to0$ uniformly in $p$, contradicting (11). This leaves open the finite nonzero physical scale needed in (4). The obstruction does not supply a matching upper bound.

## 6. Checks and scope

~~~sh
python3 -B -W error scripts/check_wilson_continuum_bridge.py \
  --upstream tmp/ym-20261028-upstream | diff -u data/wilson_continuum_bridge.json -
~~~

The optional `--upstream` argument compares 24 local source files byte-for-byte to the pinned git objects. The portable checks compare five local adapter hashes against the recorded verification, check its stated axiom lists for two endpoints, compute the adjoint traces, test (6) in 270 exact rational examples with a null state, and tabulate the disjoint-success example. These are consistency checks. Establishing a positive rate at the actual coefficients, or otherwise proving (8) there, remains open.

## 7. Open spectral gaps survive selection even with several ground states

There is a second route that needs no estimate on stationary fluctuations. Write $T=V.\mathrm{flow}.E(1)$ for one unit of Euclidean time on the **unselected continuum chamber** $V$ and $T_\xi$ for the corresponding operator on any phase chamber receiving a character $\chi_\xi$. These are positive self-adjoint contractions by the semigroup law at half time. For every such phase and every attached physical actor with the almanac heat identities,
$$
                   \sigma(e^{-H_\xi})\subseteq
                   \sigma(T_\xi)\subseteq\sigma(T).                       \tag{12}
$$
In particular, an unselected hole $(0,m)$ in energy transfers to the selected `F.action`, with no simplicity assumption on the unselected zero-energy space.

**Reading a Gram entry as one compressed word.** Let $I:V.D\to V.H$ include the entire time-fixed space and let $\mathcal A$ be the norm-closed unital ground-space algebra of `F.α.unselected`. For a positive word $A$ choose $d>0$ with all its times strictly inside $(0,d)$. Write $P_d(A)$ for `Spread.place` and $U_A=P_d(A)I$. Choose a common width for each finite list. These are bounded operators by the upstream spread structure.

For positive words $A,B$ and $k=0,1,\ldots$, the operator
$$
    U_A^* T^k U_B
      = I^* P_{2d+k}\big(\tau_d(\Theta A\,\tau_k B)\big) I               \tag{13}
$$
belongs to $\mathcal A$. Indeed `Spread.adjoints` in `YM/OS/Slabs.lean` replaces $P_d(A)^*$ by $P_d(\tau_d\Theta A)$ using homogeneity. For $k>0$ insert `Spread.blank` for $E(k)$, then use `Spread.concatenate` twice. For $k=0$ omit the blank slab and concatenate once. The two sets of times lie strictly in $(0,d)$ and $(d+k,2d+k)$. Thus the compression is exactly `Spread.atom` of a valid slab, the value of its `slot`. No projection is inserted between the two factors.

Let $[A]_\xi$ denote the phase chamber word vector. By `Resolution.receives` applied to the **whole** word in (13), and `Chamber.atBirth`,
$$
       \chi_\xi(U_A^*T^kU_B)
       =S_\xi(\Theta A\,\tau_k B)
       =\langle[A]_\xi,T_\xi^k[B]_\xi\rangle.                             \tag{14}
$$
This uses the translation by $d$ allowed in `receives`, including the reflected label and reversal. By linearity (14) holds for any polynomial of $T,T_\xi$ in place of their $k$th powers. It extends to every continuous $f$ on $[0,1]$ by uniform polynomial approximation. The compressed operators converge in norm in $\mathcal A$. A unital character is contractive here, since its value on an element belongs to the spectrum in this unital Banach algebra and the Neumann series bounds the spectral radius by the operator norm.

Take $f(x)=\operatorname{dist}(x,\sigma(T))$. Then $f(T)=0$, so all matrix elements of $f(T_\xi)$ vanish on the dense word span by (14). Spectral mapping proves the second inclusion of (12). In the reverse direction, if `Resolution.Out.ground` is available for the ensemble, the same formula integrated against its ground measure gives
$$
      \sigma(T)=\overline{\bigcup_\xi \sigma(T_\xi)} .
$$
Indeed apply (14) to the distance from the closed union. The integral gives the matrix element of $f(T)$ between $U_A\omega_0$ and $U_B\omega_0$ for the normalized empty ground vector $\omega_0$. These are the unselected word vectors by `Spread.reads`. Their span is dense. This optional converse uses no full-support property.

**From chamber to actor.** For $J_\xi$ as in §4, `bHeat_pair` at every integer time gives
$$
       \langle x,(e^{-H_\xi})^k x\rangle
             =\langle J_\xi x,T_\xi^k J_\xi x\rangle\quad(k\ge0).
$$
The case zero also follows from the isometry. Extend to continuous functions and take the distance from $\sigma(T_\xi)$ to obtain the first inclusion in (12). An arbitrary isometric compression at just one time could fill a spectral hole. The integer heat identities prevent that failure. The character step likewise needs the bounded unselected spread, its adjoint and concatenation rules, and the whole-word character property. These are upstream inputs. No new contour or full-support argument is used here.

**Sufficient difference estimate.** Put $q=e^{-m}<1$. It suffices for each member $v$ of a total set of unselected word vectors to have
$$
       \langle (1-T)v,T^n(1-T)v\rangle \le C_v(n)q^n,
       \qquad \limsup C_v(n)^{1/n}\le1                                 \tag{15}
$$
along an unbounded sequence of positive integer times, possibly depending on $v$. Indeed the left side integrates $x^n(1-x)^2$ against the positive spectral measure of $v$ for $T$. Any positive mass on $[a,b]\subset(q,1)$ gives a lower bound $a^n(1-b)^2$ times that mass, impossible along the sequence. A countable exhaustion and totality imply $\mathbf1_{(q,1)}(T)=0$. Words with pairwise distinct positive times already span densely by separated continuity of the Gram kernel. Thus a bound for individual words suffices. The same reasoning works for a single factor $1-T$ in the integrand.

By (12) the physical projection of $(0,m)$ is zero. This argument leaves the projection at zero unrestricted. For the selected point the independent upstream `Selection.Certificate.heat` gives `UniqueHeat` in `F.α.leaps`. By `Almanac.baseC` and the isometry preserving vacuum, any physical zero-energy vector maps to a time-fixed vector there. Indeed its diagonal heat pairing equals its squared norm at every time, which forces equality under each chamber contraction. Hence the selected zero-energy subspace is exactly the vacuum line. Together with `baseR` this recovers (2) at $r=m$ for the selected actor even under (15).

The extra slab identities in §7 were checked directly in the pinned source. They are outside the 24-file check of §6. Equation (15) remains a dynamical premise.
