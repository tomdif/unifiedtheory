# Small gauges from signed curvature on transverse planes

29 December 2026 · Analytic argument for review · [Application to a selected root](WILSON_SELECTED_SQUARE_ROOT_GAUGE.md) · [One crossing](WILSON_MIDPOINT_DOMINATION.md) · [Open cube](WILSON_OPEN_CUBE_GAUGE.md) · [Checks](scripts/wilson_planar_gauge_checks.py)

## 1. An ordinary Wilson estimate

Use four-dimensional periodic $SU(2)$ Wilson probability, $\beta$ multiplying half the trace. Work with embedded open cubes $Q$ of $t$ vertices per side, with internal links. Write
$$
 A_Q=\min_{g:Q\to SU(2)}
      \left(\sum_{e=(x,z)\subset Q}|g_x U_e g_z^{-1}-1|^4\right)^{1/4}.
$$
This gauge-invariant quantity is monotone in the cube and is 1-Lipschitz in the chord distance of each single link. All spatial norms in the proof are counting norms.

Fix $0<v<1/2$, $t\asymp\beta^v$ and $0<\eta<1/2-v$. Put $h=\beta^{-\eta}$. In any prescribed list of at most $\beta^a$ such cubes, for fixed $a$, and for any $B>0$, there exists a fixed $C_B$ such that, for all sufficiently large $\beta$,
$$
 \boxed{\displaystyle
 \Pr\{\text{there are at least }\lceil C_B h^{-2}\rceil
     \text{ vertex-disjoint listed cubes with } A_Q>h\}
                         \le e^{-B\beta}.}                         \tag{1}
$$
The estimate is uniform in the ambient periods larger than $2t+2$. In particular a single such cube admits a small gauge with high probability, as quantified in §6. The disjoint-cube estimate is needed for a root that depends on the Wilson sample. It does not require a boundary-preserving gauge or a small sum of the original plaquette actions.

The proof uses the sign of the curvature, the common orientation of all tests on a given crossing, and a decomposition in which large deviations are charged in the four-dimensional $\ell^2$ norm **before** forming the two-dimensional inverse. Directly summing the $\ell^4$ deviations of separate planar inverses need not give (1).

## 2. Joint domination with a separate frame on every crossing

Fix one orientation $\mu\nu$. Take $\mu$ as time. At each step let $X$ be the old spatial links and $Y$ the new spatial links transported by that step's temporal links to the old vertices. On each $\nu$ slot the oriented curvature is $F_e=\operatorname{Im}(Y_e X_e^{-1})$. For all transverse slots of the two remaining directions take
$$
       Z_e=(X_e+Y_e)/2+\xi_e/(2\sqrt\beta),\qquad
       \widehat Z_e= Z_e/|Z_e| ,
$$
with independent standard Gaussian four-vectors $\xi_e$ and arbitrary convention at zero. At each time one can choose arbitrary measurable rotations $O_e$ using **only that step's** untested $Z$ variables. The time frames here are the original old slices, with the outgoing time links integrated afresh, not a temporal gauge carried along the ring. For arbitrary deterministic real three-vectors $a_e$, simultaneously on all crossings,
$$
              \mathbb E\exp\sum_e a_e\cdot O_e F_e
                  \le\exp\left(\sum_e |a_e|^2/(2\beta)\right).       \tag{2}
$$

Here is a transfer proof to specify the frame issue. Strip off spatial half-weights $M$ for a moment. The untested factors have the Gaussian splitting $l_z(X)l_z(Y)d\Lambda(z)$ of [the midpoint identity](WILSON_MIDPOINT_JACOBIAN.md#2-two-independent-changes-of-variables-on-one-step). On tested factors $C$ is convolution by the product of $e^{\beta(\operatorname{Re}(Y_eX_e^{-1})-1)}$. It is positive. For given $z$, the [quaternion rotation inequality](WILSON_MIDPOINT_DOMINATION.md#3-twisting-a-positive-convolution), applied with $O_e^\top a_e$, bounds the tilt pointwise by the scalar on the right of (2) for this step times the kernel with a rotation of each tested $Y_e$. The latter product convolution is $C^{1/2}U_z C^{1/2}$ with $U_z$ unitary, since those rotations commute with $C$.

Let $L$ integrate the untested coordinates against $l_z$, apply $C^{1/2}$ in the tested coordinates, and include the input factor $M$. The unprojected ordinary step is $L^*L$. The upper kernel after the scalar is removed is $L^* U L$ with $U$ the direct integral of the $U_z$. It is pointwise nonnegative before operator factorization. Write $\Pi$ for averaging all spatial vertex rotations. The integral over the outgoing temporal links acts on the **right** as $\Pi$, including on a modified step. In the cyclic product every step therefore has a projection on both sides after cycling and using $\Pi^2=\Pi$. No covariance restriction on $O_e$ is needed. With time period $p$,
$$
    \|\Pi L^* U L\Pi\|_{\mathcal S_p}
          \le\|L\Pi\|_{\mathcal S_{2p}}^2
          =\big(\operatorname{Tr}[(\Pi L^*L\Pi)^p]\big)^{1/p}.
$$
This is Schatten Hölder, and $L$ is Hilbert–Schmidt by the Gaussian splitting and positive convolution trace. First use the pointwise bounds on the original integral, then apply trace Hölder to the $p$ compressed steps. Dividing by the original partition function proves (2). Different orientations will be estimated separately by a union bound.

## 3. An elementary decomposition of a sub-Gaussian array

Let $X$ be any real random vector with
$\mathbb E e^{a\cdot X}\le e^{|a|^2/(2\beta)}$ for every deterministic $a$. Let $\ell_1,\ldots,\ell_N$ be deterministic rows of Euclidean lengths at most $D$, with $1\le N\le\beta^{a'}$ for some fixed $a'$. Except on an event of probability at most $e^{-B\beta}$ one can write
$$
       X=X_{\rm reg}+X_{\rm exc},\quad
       \|X_{\rm exc}\|_2^2\le C_B,\qquad
       \max_j|\ell_j X_{\rm reg}|
                           \le C D\sqrt{\log(2\beta)/\beta}.          \tag{3}
$$
The constants may depend on $a'$. Indeed for every span $V$ of $m$ selected rows the squared projection satisfies
$$
           \mathbb E e^{\beta|\Pi_V X|^2/4}\le 2^{m/2}
$$
by testing on an independent Gaussian in $V$. Take a union over at most $N^m$ choices for each $m$. With the indicated probability, simultaneously
$$
          |\Pi_V X|^2\le C_B'+C_1 m\log(2\beta)/\beta .
$$
Start with zero span. While a row on the orthogonal residual exceeds the threshold in (3), add it to the span. Each addition increases the captured square by at least $C^2\log(2\beta)/\beta$, by projecting the offending row off the current span. Take $C^2>2C_1$. At termination the captured square is at most $2C_B'$. This proves (3) without a concentration assumption on nonlinear functions of $X$.

We use a second elementary bound on the same scale. Among polynomially many distinct faces, with the same type of exceptional probability, the sum of squared chords $|1-U_p|^2$ over chords larger than $C\sqrt{\log(2\beta)/\beta}$ is at most $C_B$. Indeed use the [face Laplace bound](WILSON_FACE_LAPLACE_ORDER.md#1-bound) for each subset, with $u=1/4$ and $|1-U_p|^2=2S_p$, then the preceding union argument. The same statement holds for independent $|\xi_e|/\sqrt\beta$ by the Gaussian moment. Constants may be increased to combine a fixed number of estimates.

## 4. The transverse inverses

Take a deterministic collection of disjoint cubes $P$ of possibly different sides $2\le s\le t$. In each cube and for each $\mu\nu$ plane location (fixed $\mu,\nu$ coordinates), work on the full square of the other two coordinates. Choose a vertex gauge $b$ minimizing the $\ell^4$ chord norm of the $\widehat Z$ links on this square. One may use a measurable minimizer by compactness, or a countable dense choice within $\beta^{-10}$ on each square. All choices use only untested midpoint slots of the same crossing. Apply (2) to the list $X=\operatorname{Ad}_b F$ over these squares, with a separate list per orientation. There is no overlap of tested slots within a list.

On each square let $D$ be the nearest-neighbor gradient and $\Delta=D^*D$ the free vertex Laplacian. Use (3) with the rows of
$$
                D\Delta^\dagger,\qquad s\,\Pi_{\rm const}.
$$
Their Euclidean lengths are at most $C\sqrt{\log(2s)}$. For the second map this follows from the $s^2$ sites. For the first use the normalized cosine eigenvectors on the open square. At index $n=(n_1,n_2)\ne0$ the eigenvalue is at least $c|n|^2/s^2$, the eigenvector is bounded by $C/s$ and its difference by $C|n|/s^2$. Sum $C/|n|^2$ over the nonzero indices. Thus, simultaneously on the collection, writing $L=\log(2\beta)$,
$$
           X=D^*J+s^{-1}H+R,\qquad
           \|J\|_\infty+\|H\|_\infty\le C L/\sqrt\beta,\qquad
           \sum_P\|R\|_{2,P}^2\le C_B .                             \tag{4}
$$
Here $J=D\Delta^\dagger X_{\rm reg}$, $H=s\Pi_{\rm const}X_{\rm reg}$, and $R=X_{\rm exc}$. The last sum also allows all six orientations with a larger constant. Include in a nonnegative number $r_P^2$ this last squared error on $P$ and the squared large chords and large noise entries of §3 on that cube, for all orientations. Count each incidence only a bounded number of times. Then $\sum_P r_P^2\le C_B$. In particular on each cube the $\ell^4$ norms of all face chords and of all untested midpoint discrepancies $|\widehat Z_e-X_e^{\rm old}|$ are bounded by
$$
                             C(s L/\sqrt\beta+r_P).                 \tag{5}
$$
Indeed normalization costs at most twice the distance of the unnormalized quaternion from the old unit link, and $|Y_e-X_e^{\rm old}|$ is a face chord. For the exceptional terms use $\ell^4\le\ell^2$. Here $X_e^{\rm old}$ denotes the spatial link, separate from the curvature list $X$ in (4).

## 5. A deterministic improvement of a preliminary gauge

Suppose on such a cube $P$ there is a gauge with link chord norm at most $C_0 h$ in $\ell^4$, and $r_P\le h$. Put the field in Coulomb coordinates $U^g=\exp(a)$, $D^*a=0$ on the four-dimensional open cube, with
$$
                              \|a\|_4\le C L h .
$$
This uses just the restoring contraction in [the open-cube proof §2](WILSON_OPEN_CUBE_GAUGE.md#2-extension-by-a-single-layer). Its input log norm is at most $C C_0 h$ and $h L^3\to0$. No small-total-action hypothesis is needed to perform this restoration from already small logs.

To change (4) to this frame, put $O_x=\operatorname{Ad}_{g_x b_x^{-1}}$ on each transverse square. On the transverse bonds
$$
          \|D O\|_4\le C\big(\|a\|_4+s L/\sqrt\beta+r_P+\beta^{-8}\big).
                                                                    \tag{6}
$$
Indeed compare $b_x\widehat Z_{xz}b_z^{-1}$ and $g_x\widehat Z_{xz}g_z^{-1}$ to one. Their two errors bound $|g_x b_x^{-1}-g_z b_z^{-1}|$ by the triangle inequality. Use minimality of $b$ on each square and (5). The adjoint map is Lipschitz and every use of a physical link here has bounded multiplicity.

Move $O$ through the divergence in (4), rotating each bond value of $J$ at one end. The error on the other end has $\ell^2$ norm bounded by $C\|D O\|_4\|J\|_4$ by Hölder. The rotated list on the left is $\operatorname{Im}U^g_{\mu\nu}$ in the actual four-dimensional gauge. Taylor expansion on each face differs from $da$ by a remainder of $\ell^2$ norm at most $C\|a\|_4^2$. Thus, using $s\le t$,
$$
 da=\sum_{\rm transverse}D^*\widetilde J+s^{-1}\widetilde H+\widetilde R,
 \qquad
 \begin{aligned}
  \|\widetilde J\|_4+\|\widetilde H\|_4 &\le C s L/\sqrt\beta,\\
  \|\widetilde R\|_2 &\le C(r_P+L^2 h^2).
 \end{aligned}                                                       \tag{7}
$$
The divergences here are within the two transverse coordinates of each face component.

Apply the open-cube curl inverse $T=d^*\Delta_2^{-1}$ with $T d a=a$ on co-closed links. Its bounds are
$$
  \|T\|_{2\to4}\le C,\qquad \|T\|_{4\to4}\le C s,\qquad
                  \|T D^*_{\rm transverse}\|_{4\to4}\le C\log(2s).
$$
For the first use the link Sobolev estimate and that $dT$ is a projection. The last two follow from the [reflected kernels](WILSON_COULOMB_BOX_LAW.md#2-open-cube-linear-estimates). In the last composition a difference is taken at the input end in an even vertex coordinate of a face. Reflect the transverse bond oddly there, with zero straddling bonds. This gives a second-difference kernel bounded by $C(1+\operatorname{dist})^{-4}$ with absolute row and column sums $O(\log(2s))$. Interpolation gives the assertion. Consequently
$$
              A_P\le\|a\|_4
                      \le C(t L^2/\sqrt\beta+r_P+L^2 h^2).          \tag{8}
$$
This is the improvement. The independent choices of transverse frame do not have to agree between different planes, since (6) differentiates only within a plane.

## 6. First failing cube and simultaneous probability

For each listed cube grow its concentric or corner-based prefixes, using here the fixed corner and sides $1,2,\ldots,t$. Suppose $A_Q>h$ and take the first prefix $P$ of side $s$ with $A_P>h$. Its predecessor has a gauge of cost at most $h$. Extend one layer in each coordinate in turn, setting the new normal links equal to one. Every new tangential link differs from the corresponding old one by a face chord in these coordinates. At most four doublings and (5) give a preliminary gauge of cost at most $C_0 h$ if $r_P\le h$, since $t L^2/\sqrt\beta=o(h)$. Thus (8) implies $r_P\ge c h$ for a fixed $c>0$ and all sufficiently large $\beta$. This conclusion also holds if $r_P>h$.

The estimates (4) and (5) were for **prescribed** disjoint prefixes. To justify this use, fix $m=\lceil C_B' h^{-2}\rceil$. Union bound over all choices of $m$ disjoint listed cubes and one prefix per cube. Their number is at most $(\beta^a t)^m=\exp(o(\beta))$, since $2\eta<1$. In §3 use $B+2$ first. The row count on each collection is polynomial with fixed exponent independent of $C_B'$ for sufficiently large $\beta$. Take $C_B'$ large enough that $m c^2h^2>C_{B+2}$ including the fixed constants of §4. The preceding deterministic conclusions now rule out $m$ disjoint failures, outside an event of probability at most $e^{-B\beta}$. Gaussian auxiliaries may be integrated out since the bad-cube event uses only $U$. This proves (1).

For a single prescribed cube, an elementary version of the same argument sets $R=0$ in (4), using individual sub-Gaussian tails for every inverse row on every prefix, and the face and noise tails in (5). At any fixed polynomial confidence the right side in (8) without the quadratic term can be taken to be $C t L^2/\sqrt\beta$. Taking the first failure at twice a sufficiently large multiple of that threshold gives
$$
        \Pr\{A_Q>C_D t\log^2(2\beta)/\sqrt\beta\}
                              \le \beta^{-D}
$$
for every fixed $D>0$ and $t\asymp\beta^v$, $0<v<1/2$. Here the preliminary norm and its restoring cost still tend to zero faster than every fixed negative power of $L$. The exponential statement (1) is about the number of disjoint exceptions and is stronger for the subsequent weighted selection.

