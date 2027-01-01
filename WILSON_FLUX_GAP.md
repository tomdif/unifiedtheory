# What fixing two electric parities does to the Wilson spectrum

21 December 2026 · [Operator estimates in Lean](UnifiedTheory/Audit/WilsonFluxGap.lean) · [Checks](scripts/wilson_flux_gap.py) · [Data](data/wilson_flux_gap.json)

**Result.** In four-dimensional isotropic SU(2) Wilson theory, force two individual spatial links to retain their electric parities at every transfer step. Each of the four resulting sectors has a copy of the original low spectrum up to a vanishing physical energy error. The three extra vacuum levels therefore force the gap of the combined filtered transfer to zero. This happens even inside the original sector of zero global electric flux on the trajectory specified in §4. Imperfect filters can place extra levels at arbitrary prescribed physical energies while leaving the original low levels in place.

**Scope.** This is an obstruction to using the [two return-link filters](CONSERVED_FLUX_SHAPES.md#an-optional-local-change) to establish a physical gap. The Wilson transfer without the filters still has an unknown neutral mass gap. The spectral comparison below is a new analytic argument using the existing Wilson twist bounds. Lean checks its operator inequalities. The gauge integral and min–max steps remain paper proofs.

## 1. Which conservation law survives

Use an even spatial three-torus with each side at least six lattice sites, mesh $a$, normalized Haar measure and Wilson price $b(1-\operatorname{ReTr}U_p/2)$ per plaquette. Write $P$ for the positive compact transfer on gauge-invariant wave functions divided by its vacuum eigenvalue. Work in the sector of trivial global electric character, which contains the positive vacuum.

Let $D_S$ flip the sign of every spatial link in $S$. These commuting involutions preserve gauge invariance. On a single link the eigenvalue is $(-1)^{2j}$ for spin $j$. If $dS=0$ modulo two, the flip preserves every plaquette and commutes with $P$. On physical states these closed flips reduce to the three global winding signs. A fundamental plaquette touching one selected link changes that link's parity. Each individual link belongs to four spatial plaquettes, so the local flips do change the magnetic weight. This is where the return edges of the Abelian graph and the Wilson links behave differently.

Pick a set $A$ of $r$ spatial links, let $G$ be the group of flips they generate modulo closed flips, and put $M=|G|$. Closed flips act trivially in the chosen sector. For two distinct links $M=4$ since their individual four-face boundaries differ. For each character $\chi$ let
$$
 \Pi_\chi=M^{-1}\sum_{S\in G}\chi(S)D_S,
 \qquad Q=\sum_\chi\Pi_\chi P\Pi_\chi
          =M^{-1}\sum_{S\in G}D_S P D_S .
$$
Here $Q$ is the modified transfer. It drops all transitions between different readings. Multiplying it by $M$ only changes the common vacuum energy. Throughout, the relevant quantities are eigenvalue **ratios**.

## 2. Uniform estimates with the original Wilson weights

Set $\ell=\log(2+b)$. For one representative per nonidentity element of $G$ define
$$
 \epsilon=\sum_{S\ne0}\|P^{1/2}D_S P^{1/2}\|,\qquad
 \eta=\sum_{S\ne0}\|P D_S P\|.
$$
For large $b$ there are absolute constants, independent of the spatial volume, such that
$$
 \epsilon\le \exp(C r e^{-4b+C\ell})-1,\qquad
 \eta\le \exp(C r e^{-5b+C\ell})-1.                    \tag{1}
$$
The first input is the [half-tick estimate, §§1–2](external/yang_mills/FullSpatialSliceElectricCenterParityAtPhysicalEnergy.txt). The second uses the isolated-square improvement in the companion mass-gap project, `circle/PROGRAM.md` §§84.1, 106.10–11. Here is the derivation to make the dependence on these inputs explicit.

* Write $J=dS$, $m=|J|$. Price deletions on $L$ prescribed faces of an even periodic four-torus cost at most $(2+b)^{C L}$ in the partition ratio. Indeed distribute each face price equally among its four incident four-cells and erase all shares of each cell touching a deleted face. This only increases the integral. Reflection through opposite site planes and Cauchy–Schwarz bound it by the geometric mean of the two reflected integrals. Normalize the mark of an erased cell by the per-cell factor of the fully erased partition relative to the original one. Among maximizing normalized patterns minimize the number of unlike neighboring pairs. A plane cutting such a pair gives two more maximizers with a strictly smaller average count, a contradiction. Constant patterns have normalized ratio one. The fully erased partition is one and the original is at least $(2+b)^{-C V_4}$ by restricting every link to a Haar cap of radius $(2+b)^{-1/2}$ about identity, with $V_4$ the four-volume in lattice cells. At most $4L$ marked cells suffice.
* Take even trace powers of $P^{1/2}D_S P^{1/2}$ on the full physical Hilbert space before restricting the norm to the neutral sector. Cyclicity puts a sign flip at every cut. Absorb the flips by changing variables on alternating time slices. Temporal weights become ordinary. At each cut the opposite magnetic half weights on every face in $J$ multiply to $e^{-b}$, leaving the face otherwise erased. The deletion estimate and the large even root give the bound $e^{-bm+C m\ell}$. In these trace arguments the periodic Wilson integral equals the physical trace by integration over temporal gauge links. The root of the vacuum-normalized untwisted trace tends to one at fixed spatial regulator.
* For $P D_S P$, the insertions are two ticks apart. Again each insertion costs $bm$. At the intervening cuts the magnetic signs on $J$ alternate. Connect faces in $J$ sharing a primal edge or a dual vertex. A four-edge component in the dual lattice is an elementary square. Its four primal faces share a single link, and their other edges occur once each. For each such face, consider the height-two prism between consecutive intervening cuts. The angles $t_\nu\in[0,\pi]$ of its ten signed face holonomies sum to at least $\pi$. Parallel transport between end holonomies uses the eight side faces and the end signs differ by $-I$. Allocate the two temporal faces on the common link with weights $1/4$, the two ends with weights $1/2$, and the six remaining temporal faces with weight one. This never charges any action share twice.
* The allocated price in units of $b$ is at least $1/4$ per prism. For $\lambda=1/6$,
  $\lambda t-w(1-\cos t)\le L_w\lambda^2/(2w)$,
  with $L_{1/4}=11/10$, $L_{1/2}=L_1=21/20$. Check $0,\pi$ and the smaller critical point, where the value is $\int_0^\lambda\arcsin(s/w)\,ds$. The increasing ratio $\arcsin(x)/x$ is bounded by $11/10$ up to $2/3$ and by $21/20$ up to $1/3$. Summing gives $\pi/6-193/720>1/4$. Erase all used faces and the remaining marked spatial faces, at most $C m$ deletions per insertion. Thus if $m_4$ counts faces in four-edge components,
  $\|P D_S P\|\le e^{-b(m+m_4/4)+C m\ell}$.
* Since $d^2=0$, components are even-degree dual graphs. Their sizes are four or at least six by bipartiteness and the side restriction. Different elements of $G$ have different $J$. Every component touches one of at most $4r$ possible root faces. A spanning tree traversal gives at most $4r C_0^j$ choices of a size-$j$ component by bounded degree. Sum over collections by multiplying one plus each candidate weight, allowing overlaps for an upper bound. Excluding the empty collection gives (1). This uses the **sum** of weights. The earlier estimates for bounded parity observations use sums of squares.

## 3. Every filtered block retains the low spectrum

Put
$$
 B_\chi=M P^{1/2}\Pi_\chi P^{1/2}=P+\Delta,\quad
 \rho=\eta+(2+\epsilon)\epsilon^2 .
$$
The nonzero eigenvalues of $B_\chi$ are exactly those of $M\Pi_\chi P\Pi_\chi$, including multiplicities, by swapping $X^*X$ and $XX^*$ for $X=\sqrt M\Pi_\chi P^{1/2}$. Fourier expansion gives $\|\Delta\|\le\epsilon$, $\|P\Delta P\|\le\eta$ since $\|P^{1/2}\|=1$. With $B=B_\chi$, expansion yields
$$
 \|B\Delta P\|\le\eta+\epsilon^2,\qquad
 \|B\Delta B\|\le\rho .
$$

Let $\lambda_j$ and $\mu_j$ denote eigenvalues of $P$ and $B$ in decreasing order. Then
$$
 |\mu_j-\lambda_j|\max(\mu_j,\lambda_j)^2\le\rho .       \tag{2}
$$
If $\mu_j\ge\lambda_j$, choose a unit vector $u$ in the first $j$ eigenvectors of $B$ such that $Bu$ is orthogonal to the first $j-1$ eigenvectors of $P$. The dimension count allows this. Thus
$$
 (\mu_j-\lambda_j)\mu_j^2\le
 (\mu_j-\lambda_j)\|Bu\|^2\le
 \langle u,B\Delta Bu\rangle\le\rho .
$$
Interchanging $P,B$ proves the other direction with $\eta$. Zero eigenvalues can be appended if needed. In particular $|\mu_1-1|\le\rho$ for every character. If $\lambda_j\ge1/2$ and $\rho\le1/16$, then $\mu_j\ge1/4$. By the mean value theorem,
$$
 \left| -a^{-1}\log(\mu_j/\mu_1)+a^{-1}\log\lambda_j\right|
 \le 18\rho/a .                                             \tag{3}
$$
Thus the original low excitations survive **inside each block**, even after independent vacuum normalization.

The same comparison lasts through an entire physical time interval. With $q=1+\rho$ and integer $n\ge0$,
$$
 \|B^{n+2}-P^{n+2}\|\le
 (q^{n+1}+1)\epsilon+nq^n(\eta+\epsilon^2).                \tag{4}
$$
Indeed the two endpoints cost $\|B^{n+1}\Delta\|+\|\Delta P^{n+1}\|$. The middle difference $B^{n+1}P-BP^{n+1}$ telescopes with $n$ copies of $B\Delta P$. This compares operators on the common space through the Gram representation $B$. No identification of local sources after the projection is assumed.

The modification is large on the original Hilbert space. For a selected single link $e$ and unit vacuum $v$,
$$
 \|[P,D_e]\|\ge\|(I-P)D_e v\|\ge 1-\|P D_e P\|\ge 1-\eta .
$$
In fact the two-link filter changes the one-step operator by a norm tending to $3/4$. The general estimate is
$$
 1-(1+\rho)/M\le\|P-Q\|\le 1-1/M.
$$
For the lower bound use $\|Q\|\le(1+\rho)/M$ from (2). For the upper bound average the differences $P-D_S P D_S$, each between $-I$ and $I$, with the identity contributing zero. This explains why (4) needs the common Gram representation and its normalization.

## 4. Artificial splitting and the physical scale

Let $\mu_{+,1}$ be the largest eigenvalue for the all-even reading. It is the largest across all readings by positivity of the averaged kernel and uniqueness of its positive ground state. For every other character,
$$
 \frac{2e^{-6b}}{a}\ \le -\frac1a\log\frac{\mu_{\chi,1}}{\mu_{+,1}}
 \ \le\ \frac1a\log\frac{1+\rho}{1-\rho}\quad (\rho<1).   \tag{5}
$$
For the lower bound choose a link on which $\chi$ is odd. In the unprojected Wilson kernel flipping just this link at the final endpoint changes four spatial half prices and one temporal price. Its kernel ratio lies between $e^{-6b}$ and $e^{6b}$, also after gauge averaging, neutral projection by closed flips and averaging over $G$. Pair the two final fields in the integral acting on an odd eigenfunction $f$. Their difference in weights is bounded by $\tanh(3b)$ times their sum. Hence $|Qf|\le\tanh(3b)Q|f|$. Taking the norm and using $-\log\tanh(3b)\ge2e^{-6b}$ proves the lower bound. The upper bound follows from (2). The first excited level of the combined filter may be even lower, so **only the upper bound** applies to its gap.

On the trajectory $b/\log(1/a)\to c_G=11/(3\pi^2)$ used in the [Wilson parity analysis](external/yang_mills/FullSpatialSliceElectricCenterParityAtPhysicalEnergy.txt), two links give $\rho/a\le a^{5c_G-1+o(1)}$ with $5c_G-1\simeq0.857555$. More generally (3) and (4) give vanishing errors for $n=O(1/a)$ and $r\le a^{-s+o(1)}$ whenever $0\le s<5c_G-1$. Indeed $\eta/a$ and $\epsilon^2/a$ then both vanish. These estimates are uniform in the ambient spatial volume and require the stated slope for the stated Wilson price convention.

## 5. Imperfect filters can set extra masses by hand

Retain a fraction $h_i\in[0,1]$ of the transfer amplitude whenever the parity of link $i$ changes. Use the product of the two fractions if both change. This is the analogue of using [imperfect return-link phases](CONSERVED_FLUX_SHAPES.md#an-optional-local-change). For $s=(s_1,s_2)\in\{0,1\}^2$ the modified transfer and weights are
$$
 Q_h=\sum_s w_s D_s P D_s,\qquad
 w_s=\prod_{i=1}^2\frac{1+(-1)^{s_i}h_i}{2}.
$$
Indeed on each pair of parity sectors the conjugation contributes a sign exactly when a flipped link changes parity. The independent average gives the claimed multiplier. Thus $h_i=0$ enforces conservation and $h_i=1$ leaves the link unrestricted.

Put $\alpha_s=w_s/w_0\le1$. From four copies of the physical space to one, form the row operator $X$ with entries $\sqrt{\alpha_s}D_sP^{1/2}$. Then $XX^*=Q_h/w_0$, and the diagonal of $X^*X$ is $P_0=\bigoplus_s\alpha_s P$. Its off-diagonal part $R=X^*X-P_0$ satisfies
$$
 \|R\|\le\epsilon,\qquad \|P_0 R P_0\|\le\eta .
$$
In fact for each fixed $u=s+t\ne0$ modulo two there is only one block per row and column. It equals $P^{1/2}D_u P^{1/2}$ times a scalar at most one. Sandwiching by $P_0$ gives $P^{3/2}D_u P^{3/2}$ times a scalar at most one. The norm for each such permutation of blocks is the maximum block norm. Sum over $u$.

Since $\|P_0\|=1$, (2)–(4) apply with $B=X^*X$ and reference $P_0$. Write $E_j=-a^{-1}\log\lambda_j$. **Sort together** the four lists
$$
 E_j + s_1 m_1 + s_2 m_2,\qquad
 m_i=\frac1a\log\frac{1+h_i}{1-h_i}.
$$
Omit lists with infinite offset. For $\rho\le1/16$ each entry below $(\log 2)/a$ differs from the corresponding vacuum-normalized energy of $Q_h$ by at most $18\rho/a$. This comparison allows degeneracies and crossings and is uniform in $h_1,h_2$. For example if $h_i=\tanh(a M_i/2)$ for fixed positive $M_i$, the first excitation is within $18\rho/a$ of $\min(E_2,M_1,M_2)$ for sufficiently small $a$. The filter alone can produce an apparent finite energy scale. It cannot raise a surviving lower neutral excitation.

**The remaining task.** Even within one reading, (3) transfers a positive physical lower bound on the second energy in either direction, up to a vanishing error when that energy stays bounded. The untouched multiplicities include all integer spins and their gauge-invariant couplings. For example an adjoint plaquette trace is nonconstant and commutes with every local parity. A proof must still control the decay of neutral correlations on a dense physical family, as required by the [reconstructed heat criterion](external/yang_mills/HeatGap.lean). Discarding the extra vacuum copies supplies no such estimate. The mass gap of the original unfiltered model remains open.

## 6. A neutral-sector test on growing cubes

The [companion mass-gap project](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/neutral/target.md) asks in (N21) for cubes of side $n$ divisible by eight, $c_*=3\pi^2/11$, and every nontrivial closed $I\subset(c_*,c_*+\epsilon_0)$ for some $\epsilon_0>0$. Its open dynamical test is
$$
 \liminf_{b\to\infty}\min_{(\log n)/b\in I}
 \frac{\log(n\gamma_b^0(n))}{b}>0
$$
where $\gamma_b^0=-\log\lambda_2$ is the first neutral energy in lattice ticks with the original vacuum normalized to one. That project's pressure and continuum hypotheses are separate.

**Equivalent test.** In this criterion one may replace $\gamma_b^0$ by the internal gap $-\log(\mu_2/\mu_1)$ of any **one** allowed parity block, even for $r\le\exp((\sigma+o(1))b)$ chosen links with $0\le\sigma<5-c_*$, after shrinking the open window if needed. The $o(1)$ here is uniform over the indicated cubes. The choice of block and links may vary with the cube. This includes the all-even block.

To see this, cap either energy at $\log2$. At the scale tested, the cap itself satisfies the required strict exponential bound on multiplication by $n$, so capping does not change the test. For $g(x)=-\log\max(x,1/2)$, the bound $|g(\lambda_2)-g(\mu_2)|\le8\rho$ follows from (2). If both arguments are below $1/2$ they agree after capping, otherwise their difference is at most $4\rho$ and $g$ is 2-Lipschitz. Since $\mu_2\le\mu_1$ and $|\mu_1-1|\le\rho$, normalizing $\mu_2$ costs at most another $2\rho$ in $g$. By (1),
$$
 \rho\le e^{-(5-\sigma-o(1))b}+e^{-(8-2\sigma-o(1))b}.
$$
Here $\sigma<5-c_*<3$. Choose $c_*+\epsilon_0<5-\sigma$. Then the two capped tests after multiplication by $n$ differ by at most $10n\rho\to0$ exponentially, uniformly throughout the window. This proves equivalence in both directions.

In contrast, for two independent links the combined transfer has first energy at most $\log((1+\rho)/(1-\rho))$ in ticks by (5). Its product with $n$ tends to zero on that same small window, irrespective of the original gap. The distinction between a single block and the combined transfer matters at precisely the scale of (N21). The equivalence supplies no lower bound inside the block.

## Reproduction

```sh
python3 -B scripts/wilson_flux_gap.py
lake env lean UnifiedTheory/Audit/WilsonFluxGap.lean
lake build UnifiedTheory.Audit.WilsonFluxGap
lake env lean scripts/CheckWilsonFluxGap.lean
```

The Python check enumerates the two incident links' boundary sizes $0,4,4,6$ on a periodic lattice. It tests (2), (4), kernel ratios and the Gram spectra on finite samples of the temporal-gauge kernel with the other links frozen. The maximum discrepancy in the Gram spectra, including five imperfect-filter settings, and the two constructions of $Q$ is below $5\times10^{-15}$ in the saved run. These are algebra checks on a restricted kernel. None estimates a physical mass. Lean checks the two sandwich bounds and the repeated-step comparison given their operator hypotheses.
