# An Airy triplet on the Boolean tangent cube

Research note • 18 December 2026 • scope limited to the hypotheses below

**Main result.** On the elementary three-cube, the existing order-dual-even volume profile, used as a physical weight for a moving one-flip band, gives full unitary holonomy. Its commutator group acts as a genuinely complex colour triplet. A uniform weight gives Abelian transport in the same family. An alternative in which the weighting is a mere coordinate change also gives Abelian transport. A second joint clock can restore mixing even under uniform weights. The difference identifies a precise question for the microscopic dynamics.

This is a proposed construction for [the complex colour problem](GAUGE_AND_ALPHA_GATES_2026-10-25.md). It does not derive a preferred microscopic law, three macroscopic dimensions, dynamical quarks or a Yang–Mills action. Results about six tangent directions below refer to a parameter manifold. See §4 for a four-dimensional restriction.

## 1. The source of the triplet

[Weinstein at 13:05](https://www.youtube.com/watch?v=93GWss8rlAY&t=785s) identifies a 24 within a 144, then [at 16:25](https://www.youtube.com/watch?v=93GWss8rlAY&t=985s) suggests a Rarita–Schwinger pullback. OpenAI's [release](https://github.com/openai/math/blob/main/history.md#december-4-2026) gives two routes to exotic smooth four-spheres. Its [Lean scope](https://github.com/openai/math/blob/main/lean/docs/381.md) establishes the negative answer to smooth Poincaré in dimension four by an argument that differs from the manuscripts. None of the physical identifications in this note follow from that theorem.

The [equations](https://github.com/openai/math/blob/main/preprints/The-exact-Yamabe-invariant-of-an-exotic-four-sphere-December-4-2026/build/E-equations.tex) are $D_A\psi=0,\ F_A^+=\mu(\psi)$. The lifted internal module $W=(2,2,2,3)$ of $SU(2)^4$ has complex dimension 24. The real form of $S^+\otimes W$ has real dimension 48. The last 3 is a real adjoint before complexification. For the family with an orthogonal vector of dimension $r$ instead, the [sharp unit moment minimum](https://github.com/openai/math/blob/main/preprints/Polynomial-monopole-degrees-and-infinitely-many-exotic-four-spheres-December-4-2026/build/D-purity.tex) is $\max(4/r-1,0)/8$. Three is the last positive case. This explains a geometric reason for the triplet.

The useful object is [Lemma 5.1](https://github.com/openai/math/blob/main/preprints/The-exact-Yamabe-invariant-of-an-exotic-four-sphere-December-4-2026/build/E-shell.tex). Write $0=+$ and $1=-$. Its distinguished representative on the complex moment shell is

$$
v_*=\sum_i T_i\otimes e_i,\qquad T=(|100\rangle,|010\rangle,|001\rangle).
$$

Here $e_i$ are orthogonal real tags in the fourth factor. After normalization, tracing out the tags gives $TT^\dagger/3$. The shell stabilizer is Klein four. The paper's separate cyclic reduction in §5.2 gives $SU(2)_{\rm diag}\times U(1)$. There is no $\mathfrak{su}(3)$ inside $\mathfrak{su}(2)^4$, since a nonzero projection of the simple algebra would have to be injective. The following construction instead studies the connection of a moving three-plane.

The choice of **one complex spin component** matters. For the normalized superposition $(a v_*+b jv_*)/\sqrt3$ with $|a|^2+|b|^2=1$, trace over $C,D$ to get $\operatorname{diag}(|a|^2,1,1,|b|^2)/3$ in $AB$. The only rank-three choices have $ab=0$. Tracing out spin as well gives $\operatorname{diag}(1,2,2,1)/6$, of rank four. The full spin trace on $ABC$ likewise keeps layers one and two. An oriented choice or separate physical sectors must be explained.

## 2. Match the causal cube and specify what was added

[The direction quotient](UnifiedTheory/Audit/KFCausalDiamondDirectionCover.lean) gives three origin directions on the Boolean cube of subsets of $ \{A,B,C\} $. Identify each Airy column with the corresponding atom. This respects permutations of the bit labels. The cube is an input to this calculation. Its emergence as the typical tangent neighbourhood is open.

[The existing shape density](UnifiedTheory/Audit/KFCausalSetGeometricOrientationDynamics.lean) averages the normalized inclusive past and future counts. On a vertex of layer $m$, those counts are $2^m,2^{3-m}$ and each sums to 27 over all vertices. Thus the per-vertex shape is $(2^m+2^{3-m})/54$. In layer order multiply by 18 to obtain $G=(3,2,2,3)$, a diagonal metric on eight vertices. This uses the time-even channel. It is unchanged by the simultaneous relabelling of bits and by the diagonal sign ambiguity at the Airy representative.

**Additional hypothesis.** Let $R=R_A\otimes R_B\otimes R_C$ be physical orientations relative to this fixed cube. Take $S=(G/2)^{1/2}$ and let $E_R=\mathrm{im}(SRT)$. Write $Q_R$ for an orthonormal frame and $P_R=Q_R Q_R^\dagger$. Project the fixed ambient derivative onto the band. On a discrete step use

$$
L_{t\leftarrow s}=\mathrm{polar}(Q_t^\dagger Q_s).
$$

Only nonsingular overlaps are used. Under $Q_s\mapsto Q_s h_s^\dagger$ the result is $h_t L_{t\leftarrow s}h_s^\dagger$. The model supplies no arbitrary colour matrices as inputs. It does assume the filter, physical controls, an isolated sector and a transport prescription. A generic projection onto a new subspace loses norm. The polar factor is an additional finite-step choice whose infinitesimal limit is projected parallel transport.

A possible finite Hamiltonian is $H_R=S^{-1}R(N-I)^2R^\dagger S^{-1}$ with $N$ the bit-count operator. Its kernel is $E_R$. Write $B=(N-I)R^\dagger S^{-1}$, so $H_R=B^\dagger B$ and $BB^\dagger\ge (2/3)(N-I)^2$ with the same nullspace as $(N-I)^2$. Thus every positive eigenvalue of $H_R$ is at least $2/3$. This is an eight-state gap. The Hamiltonian was constructed to realize the band. There is no inference to the Yang–Mills mass gap.

## 3. Why the mixing survives

Write $G=(a,b,c,d)$ in positive layer weights. At identity $Q=T$. For bit $i$ use $X_i=i\sigma_x^{(i)}$ and $Y_i=i\sigma_y^{(i)}$. These are the imaginary symmetric and real antisymmetric combinations of the two directions of a cover move. For $K$ among the six generators, $D_K=KT$ lands in layers zero and two. Those layers are normal to $T$, so the orthonormalization contributes no normal derivative. In anti-Hermitian convention,

$$
bF(K,L)=D_K^\dagger G D_L-D_L^\dagger G D_K.
$$

The two ways to interchange labels $i,j$ run through the empty vertex and the double flip $ij$. Their contributions cancel precisely when $a=c$. Put $x_{ij}=E_{ij}-E_{ji}$, $y_{ij}=i(E_{ij}+E_{ji})$, $z_i=iE_{ii}$, and $Z=\sum_i z_i$. For distinct $i,j$ the formula gives

$$
b F(X_i,X_j)=b F(Y_i,Y_j)=(a-c)x_{ij},\quad
b F(X_i,Y_j)=-(a-c)y_{ij},\quad
b F(X_i,Y_i)=2c Z-2(a+c)z_i.
$$

For the shape density these are $x_{ij},-y_{ij},4Z-10z_i$ after multiplication by two. Summing the last three gives $2Z$. This yields all nine basis elements directly. [The Ambrose–Singer theorem](https://www.math.uni-bielefeld.de/~haydys/teaching/tcc11holonomy_files/holonomygroups.pdf#page=22) gives restricted holonomy $U(3)$ on this parameter family. The derived group is $SU(3)$, whose defining triplet and its conjugate have different actions of the central cube root of unity.

An independent exact check uses the 15 pairs of axes in lexicographic order, with the axes $X_A,Y_A,X_B,Y_B,X_C,Y_C$. Flatten $bF$ by imaginary diagonals and real/imaginary parts of upper entries 01,02,12. The minor on zero-based rows 0,1,2,3,4,9,10,11,14 is
$8(a-2c)(a-c)^6(a+c)^2$. Shape gives $-200$. At $a=2c$ the span at this point is traceless of rank eight. No global disappearance of the determinant line follows.

**Does this select three?** On the Boolean $n$-cube the shape weights are proportional to $2^m+2^{n-m}$. The off-diagonal coefficient is $a-c=3(2^{n-2}-1)$. On the diagonal the eigenvalues are $-2(a+c)$ on differences and $2((n-1)c-a)$ on the trace, before dividing by $b$. For $n=2$ only one curvature direction survives. For $n=3,4$ the trace terms are positive by substitution, and for $n$ at least five one has $(n-1)c-a=4n-5+(n-5)2^{n-2}>0$. Thus three is the smallest dimension with non-Abelian full mixing in this family, and higher dimensions work too. This $n$ varies the number of bits. The paper's $r$ varies the tag dimension with three bits fixed. Conflating these variables would give a spurious uniqueness argument.

## 4. One clock, three spatial variations

Restrict to $R(t,x)=\bigotimes_i \exp(t\,i\sigma_x + x_i i\sigma_y)$. The common clock generator is $i$ times the undirected cube adjacency. The three spatial derivatives are the signed up/down differences in the three direction classes. This is a permutation-symmetric choice of four controls. Interpreting them as physical space and time is a hypothesis. No Lorentz symmetry has been proved.

For the shape profile the three spatial curvatures span $\mathfrak{so}(3)$. Each mixed curvature, multiplied by two, is $4Z-10z_j-\sum_{i\ne j}y_{ij}$. These three are independent. Together the six generators and their first brackets have rank nine over the reals, checked with exact rational arithmetic in [the script](scripts/airy_colour.py). Hence this restricted local family also has full holonomy. A simultaneous change of scale of the clock by any nonzero constant leaves this rank unchanged.

| Input family | Curvature rank at origin | Rank including first brackets |
|---|---:|---:|
| Real spatial variations alone | 3 | 3 |
| Two fully variable bits with the third frozen | 4 | 4 |
| Shared imaginary clock and three real variations | 6 | 9 |
| Six independent variations | 9 | 9 |
| Uniform weights with six variations | 3 | 3 |

Real controls keep every frame real, so continuous holonomy there is confined to $SO(3)$. In the uniform family the basis columns are product vectors differing on two sites. A derivative changes one site, so all off-diagonal connection entries vanish at every point. **Coordinate control.** Even with $G$ present one can take $R_G=S^{-1}RS$. It is unitary in $G$, and $SR_GT=RST=RT$ at the chosen normalization. This cancels the entire effect. Physical state selection relative to a fixed weight is the essential new assumption for the independent bit rotations.

The [Weyl walk](GAUGE_WALK_COUPLING.md) was tested using its lattice and spin projectors, generalized to three colour components. On a periodic $3^3$ grid take $x_i=0.32\sin(2\pi n_i/3)$ and clock $0.17t$ at integer times 0 and 1. Recompute links from the frames after independent local changes at both times. On the 162-dimensional step the Frobenius defects of unitarity and covariance are below $3\times10^{-14}$. Two spatial plaquettes have commutator norm about 0.00184. The purely spatial test alone would also allow real rotations. The clock and exact bracket calculation matter. No link dynamics or continuum limit is included.

### Where could the clock come from?

The existing [orientation channel](UnifiedTheory/Audit/KFCausalSetGeometricOrientationDynamics.lean) gives a concrete test. Its odd profile is half the difference of normalized inclusive past and future volumes. The earlier balanced-birth result selects a relative phase of $\pm i$ given its unit norm and balanced complementary norm. **Added dynamics** would have to turn that amplitude into a diagonal generator $iO$ and allow commutators with the real skew shifts. A static diagonal lift alone moves none of the three basis columns out of their span at the origin.

1. On an individual cover (two-chain), $O=\mathrm{diag}(-1,1)/6$. Direct multiplication gives $3[Y,iO]=i\sigma_x$ with $Y=i\sigma_y$. Extending to all parallel edges and summing gives the exact clock on page 5. The other phase choice reverses its sign.
2. Compute the same profile on the whole cube. In layers it is $O=(-7,-2,2,7)/54$. Then $54[\sum_i Y_i,iO]$ is an imaginary symmetric adjacency with edge strengths 5,4,5 on the three interfaces. This is a different, joint control outside the product-rotation ansatz. It defines a local family by exponentiating the new generator and the three real shifts. The global product-sphere Chern calculation below applies to the original family only.

The entries below are exact real ranks at the origin with zero, one and two rounds of brackets with the original curvature matrices. Each case includes the three spatial controls. The script computes the contractions after removing the tangential components.

| Clock | Shape weights | Uniform weights |
|---|---|---|
| Direct diagonal orientation | 3 → 3 → 3 | 0 → 0 → 0 |
| Commutator on each cover | 6 → 9 → 9 | 3 → 3 → 3 |
| Commutator on whole cube | 6 → 9 → 9 | 3 → 6 → 9 |

This refines the control. The [exchangeable volume projection](UnifiedTheory/Audit/KFCausalSetGeometricVolumeAction.lean) averages the shape to $1/8$. For the cover clock the effect would be lost. Interpolate linearly between this mean and shape by a fraction $s\in[0,1]$ of the shape residual. In the normalization used above, $a=(9+3s)/4$, $b=c=(9-s)/4$. The spatial exchange coefficient is $4s/(9-s)$. The whole-cube clock can generate noncommuting transport even at $s=0$. Its purely spatial curvatures at the origin still vanish there. Mixed loops and their commutators are needed to distinguish the two clocks. This is a counterexample to the stronger claim that nonuniform band weighting is necessary for every control law. Neither coupling follows from the order alone.

## 5. What the 24 inside 144 establishes

Take the compact representation calculation, or the corresponding complexified Lie algebras. In [Geometric Unity](https://geometricunity.nyc3.digitaloceanspaces.com/Geometric_Unity-Draft-April-1st-2021.pdf#page=52), equation (11.6) pairs the 144 with four-dimensional spin one-half. The four-dimensional spin-three-halves piece there pairs with a 16. Equation (12.22) is the proposed higher-dimensional vector-spinor pullback. A branching match and an equivalence of differential operators are different claims.

Use the subgroup for which $10=3_A+3_B+(2_C,2_D)$ and $16=(2,2,2,1)+(2,2,1,2)$. The two chiral spinors have the same restriction here. The gamma-traceless vector-spinor restricts as $10\otimes16-16'$. Clebsch–Gordan multiplication gives a single $(2,2,2,3)$, from $4_{CD}$ times $(2,2,1,2)$. Equivalently take the Pati–Salam piece $(\bar4,2,3)$ up to chirality conventions and restrict the 4 to $(2,2)$ under $\mathrm{Spin}(3)\times\mathrm{Spin}(3)\subset\mathrm{Spin}(6)$. See [Antusch et al., Table 11](https://d-nb.info/1210005603/34#page=50) and [Andrianopoli et al., Appendix D](https://inspirehep.net/files/78e7e27e976257e40585f2dbc303ef58#page=61). This subgroup is crucial.

Regroup $3_A+4_{CD}$ as 7 and leave $3_B$ as 3, matching [the typed split under study](UnifiedTheory/LayerC/ChamberSpin10Bridge.lean). Under this $\mathrm{Spin}(7)\times\mathrm{Spin}(3)$, the 144 becomes $(48,2)+(8,4)+(8,2)$. The Airy module lies in $(48,2)$ and is absent from the 16. The choice of grouping is extra data. This does not force a family, a particle mass, a chamber spectrum or a measured field.

### Global check on the literal bundle interpretation

At the paper's counting charge $q=(-1,-1,-1,0)$, the doublet numbers $q_i=\langle c_2(U_i),[X]\rangle$ yield index $-12-4(q_A+q_B+q_C)-24q_D=0$. For the above 10-vector the Pontryagin number is

$$
\langle p_1(3_A\oplus3_B\oplus4_{CD}),[X]\rangle
=-4(q_A+q_B)-2(q_C+q_D)=10.
$$

Indeed the adjoint has roots $0,\pm2x$ and the four has $\pm x_C\pm x_D$ with $c_2(U_i)=-x_i^2$. In contrast, the vertical bundle of metrics along a section in Weinstein's draft (pp. 19, 28) is $\mathrm{Sym}^2 T^*X$. For tangent roots $\pm x,\pm y$, its nonzero root pairs are $\pm 2x,\pm2y,\pm(x+y),\pm(x-y)$. Therefore $p_1=6p_1(TX)$, whose integral is zero by the signature theorem on a homotopy four-sphere. This rules out identifying these bundles **over the same base at this charge with this embedding**. It leaves other data and local analogies open.

The colour band has a related limitation. Over the three spheres of orientations let $L_i$ be the tautological line with $c_1=-x_i$, $x_i^2=0$. The constant invertible $S$ preserves the isomorphism type of $\bigoplus_i L_i^\perp\otimes_{j\ne i}L_j$. The roots are $2x_i-\sum_j x_j$, so $c_1=-\sum x_i$ and $c_2=c_1^2$. Smooth pullbacks from this family to a homotopy four-sphere give $c_2=0$ because $H^2=0$. A nonzero instanton sector needs extra global data. The original charge −1 doublets cannot split into lines there. On just one parameter sphere, direct polar-link integration gives determinant degree −1 for both the uniform and shape profiles, consistent with the [separate causal monopole work](MONOPOLE_CAUSAL.md). This checks degree on the control sphere, not on a recovered causal nerve.

## 6. Where matter enters

The [minimal Higgs phase file](UnifiedTheory/LayerA/SMMinimalHiggsPhase.lean) assumes complex colour for all coloured multiplets, representation bounds, Yukawa completeness with a nonzero Higgs charge, coloured matter and the Witten parity constraint for the lower bound. The band supplies a complex triplet candidate. One still has to show that physical quarks are its sections and that the other hypotheses hold. Even the order itself allows arbitrary groups on a diamond if links are free, as [the universality theorem](UnifiedTheory/Audit/CausalOrderGaugeUniversality.lean) explains.

Embed $U$ as $\mathrm{diag}(U,\det U^{-1})\in SU(4)$. For a permutation this line restricts to the [CSpec sign](CAUSAL_CSPEC_DETERMINANT_CHIRALITY.md), but every odd determinant power does too. The inverse is selected here by determinant one. Full $U(3)$ does not preserve the original zero-sum two-plane, so that chirality carrier must stay separate or be reconstructed. For $U=zI_3$ the four weights are $(1,1,1,-3)$, the $3(B-L)$ pattern.

Assume a weak doublet of the four and two weak singlets of its dual twisted by opposite determinant powers $\pm k$. In order $(Q,u^c,d^c,L,e^c,\nu^c)$, the resulting $6Y$ values are

$$
(1,-1-3k,-1+3k,-3,3+3k,3-3k).
$$

The four anomaly sums and even doublet count in [the anomaly file](UnifiedTheory/LayerC/AnomalyCancellation.lean) pass for every rational interpolation. Determinant characters require integers. A neutral colourless weak singlet forces $k=\pm1$, equivalent by swapping the singlet blocks. At $k=1$ the list agrees with `smGenerationWithNu` and the first five charge ratios agree with `smOneGeneration`. This does not select that multiplet ansatz, the number of generations, a Higgs sector, or a coupling constant.

## 7. Secondary checks and limitations

**Single pair.** Selecting one spin component and tracing two factors gives a three-plane complementary to a product line in $\mathbb C^4$. Relabel the missing north line as $|00\rangle$. Use the frame $(a^\perp b,a b^\perp,a^\perp b^\perp)$, where $a^\perp=(-\bar a_1,\bar a_0)$. With the spectator $b$ fixed, follow the ray loop

$$
N\to(N+S)/\sqrt2\to S\to(N+e^{i\theta} S)/\sqrt2\to N
$$

with $N=|0\rangle,\ S=|1\rangle$ here. The missing and partner overlap products are $e^{-i\theta}/4,e^{i\theta}/4$. A stem setting the spectator to $b$ fixes the full first-bit-south block. Returning along that stem gives a rank-one phase on any ray in the 1,3 plane. Exchanging the bits gives the 2,3 plane. Three adjacent Givens rotations in order 1,3,2, each resolved into two spectral phases, and three diagonal phases suffice for arbitrary $U(3)$. The script tests 48 targets. In contrast, the pointwise curvature has rank four and annihilates the double flip. Co-moving ambient links make each such loop trivial. This is a different construction from the symmetric volume model.

**Alternative edge analyzers.** `symbolic_contrast` uses $G=3I+u\sigma_x^A+v\sigma_x^B+w\sigma_x^C$ with real strengths in $[-1,1]$. On each cover the edge sum and difference are weighted by $\sqrt{(1\pm u_i)/2}$. The square Gram gives this $G$. For equal $t$ a minor of $9F$ is $3072t^{14}(t^2-6)(t^2+9)$. At $|t|=1$ only the local calculation is claimed. The unequal polynomial appears in the JSON. Lean bounds its last factor and proves the displayed product nonzero for nonzero contrasts. This construction needs an extra phase reference and is not invariant under all the Airy sign lifts. Changing the number of input directions to 4 through 8 gave the corresponding full ranks $n^2$ numerically. Such mixing cannot explain the choice of three by itself.

## 8. Reproduce and assess

From this repository with the imported modules built, use Lean 4.28.0 and Python 3 with NumPy and SymPy. The recorded run used the current dependency cache and the following focused checks.

```sh
lake env lean -o .lake/build/lib/lean/UnifiedTheory/Audit/AiryColour.olean UnifiedTheory/Audit/AiryColour.lean
lake env lean -o .lake/build/lib/lean/UnifiedTheory/Audit/AiryVolumeColour.olean UnifiedTheory/Audit/AiryVolumeColour.lean
lake env lean scripts/CheckAiryColour.lean
python3 -W error scripts/airy_colour.py > /tmp/airy_colour_run.json
```

- [AiryColour.lean](UnifiedTheory/Audit/AiryColour.lean) checks spin conditioning, phase products, conditional Lie span, the local blind direction, the alternate polynomial bound and the charge tests.
- [AiryVolumeColour.lean](UnifiedTheory/Audit/AiryVolumeColour.lean) imports the project's actual shape definition, evaluates it on the cube, computes finite weighted tangent contractions and proves `shape_spans`. [The axiom audit](scripts/CheckAiryColour.lean) prints 21 results. The projection geometry, differential statements, four-control restriction and characteristic classes are outside that Lean proof.
- [The computation](scripts/airy_colour.py) and [saved output](data/airy_colour.json) separate exact SymPy ranks and integer multiplicities from floating-point tests. Floating-point residuals can differ in the last few digits or near machine zero. Compare them by tolerance. Repeated runs agreed on the discrete results.
- The four-control pullback admits at most six curvature matrices at one spacetime point. Its Lie closure can be larger. Near constant controls its field strength starts at second order in their gradients. This leaves the free gluon spectrum and gauge dynamics unexplained.

**Decision test.** Derive the projected update from the candidate transfer operator without supplying colour links. Measure whether it physically weights the empty vertex and the double flips differently, whether the imaginary clock survives in the same frame, and whether the low sector follows $SRT$ or the cancelling $SR_GT$. Demand stable noncommuting plaquettes under refinement and a gauge-invariant response with the required propagating modes. For the joint clock test spatial and mixed loops separately. A flat or real transport law falsifies this proposed route even if the representation match remains true.


