# Attacking the shared Airy clock

18 December 2026 · follow-up to [the original construction](AIRY_COLOUR.md)

**Decision.** Keep the conditional holonomy calculation. Reject a direct identification of the endpoint model with the weak-field colour sector. There is no transverse linear response about a homogeneous clock background. There is also a concrete local extension that passes a stronger test. It requires independent bond variables, a coherent reference path and a correlated action. Those additions carry essentially the local degrees of freedom of a gauge link.

This audit compares three constructions. The first is the repository's scalar harmonic birth law and its existing directional-current map. The second is the earlier proposal to use a geometric three-plane at each site. The third is an explicitly added family of internal bond controls. Passing a test in the third construction does not supply a missing assumption in either of the first two.

## 1. The microscopic source fails a direct test

Use the parent consisting of three incomparable events. Its possible labelled past sets form the Boolean three-cube. This gives a concrete test of the putative identification of Airy labels with precursor choices. It does not assume all physical neighbourhoods are antichains.

The [interacting chiral law](UnifiedTheory/Audit/KFCausalSetCompleteChiralLaw.lean) assigns raw weight $\lambda^{m(m-1)}(\pm i)^m$ to a size-$m$ subset here, because every selected element is maximal. The [harmonic choice](UnifiedTheory/Audit/KFCausalSetMultiplicityCorrectedRunning.lean) gives $\lambda=35/24$ at rank three. Each of the singleton precursors has exactly the same amplitude, independent of $\lambda$. Swapping the selected labels gives the same unlabelled child. Their coherent contribution to the aggregate is $3(\pm i)$ before the common normalization.

Even if the three labels are kept, the [actual centred directional birth current](UnifiedTheory/Audit/KFCausalProduct3SheetBridge.lean) subtracts their mean. On this proposed input the result is zero, including after multiplication by a common normalization or a layer-one shape weight. [The Lean file](UnifiedTheory/Audit/AiryClockAttack.lean) proves these statements using the repository's definitions. This rules out extracting a triplet of independent branch amplitudes this way. A zero current alone cannot rule out a carrier of possible excitations on other states.

A second constraint comes from [the causal clock](CAUSAL_ORDER_CLOCK_BRIDGE.md). If two paths enumerate the same ideal and transport must give a unique state for every input, their products agree. A nontrivial colour loop must compare physically distinct paths or keep a path record. It cannot be identified with a choice of enumeration of independent births.

## 2. What holonomy does and does not buy

Keep the original product-rotation family with one shared clock and three real spatial parameters $q=(t,x_1,x_2,x_3)$. On each bit the rotation is $\exp(t i\sigma_x+x_j i\sigma_y)$. The orthonormal frame $Q(q)$ is the polar factor of $S R(q)T$, with $T$ the three single-flip columns and $S^2$ equal to the shape weights $(3,2,2,3)/2$ by layer. A physical bond was assigned the unitary polar factor of $Q(q_y)^\dagger Q(q_x)$. Work on nonsingular overlaps. The same first-order argument applies to other smooth frame families.

### A flat, constant state has no linearized plaquette field

At $q_x=q_0+\epsilon v_x$ write $A_x=Q_0^\dagger dQ(v_x)$. It is anti-Hermitian because $Q^\dagger Q=I$. The overlap and its polar factor both have expansion $I+\epsilon(A_x-A_y)+O(\epsilon^2)$. The linear terms sum to zero on **every** closed path, including arbitrary variation patterns on a fixed lattice. The statement is invariant under local frame changes. In a smooth branch near the identity the determinant-one projection has the same cancellation.

For the [Wilson reference action](https://arxiv.org/pdf/1207.5999#page=9), $s=1-\mathrm{Re\,tr}(W)/3=\|W-I\|_F^2/6$. Hence $s=O(\epsilon^4)$ with **zero Hessian** in these controls. This is a statement about field amplitude on a fixed lattice, distinct from powers of mesh spacing. It also applies to a smooth action stationary at flat holonomy with a finite Hessian there.

For a square with corners $0,\epsilon u,\epsilon(u+v),\epsilon v$, the leading coefficient is $\|F^0(u,v)\|_F^2/6$, with $F^0$ the traceless curvature. The earlier algebra gives $1/12$ for two spatial axes and $53/18$ for a clock and spatial axis. Direct finite links at $\epsilon=1/512$ give 0.0833328 and 2.9444269 after division by $\epsilon^4$. Halving the amplitude divides the cost by 15.9997 in both cases. A nonzero quadratic term would give a factor of four.

### A moving homogeneous clock still misses the waves

For a smooth control field $\phi$, pull back a connection $\mathcal A_a$ as $A_\mu=\mathcal A_a(\phi)\partial_\mu\phi^a$. Differentiate and subtract a frame change. In the convention $F=d\mathcal A+\mathcal A\wedge\mathcal A$ one obtains

$$
\delta A_\mu-D_\mu(\mathcal A_a\delta\phi^a)
=\mathcal F_{ab}(\phi)\,\delta\phi^a\,\partial_\mu\phi^b.
$$

For any spatially homogeneous background only the temporal component can survive. The spatial linearized magnetic curvature is zero. In a local flat frame the electric response is a spatial gradient. At nonzero spatial momentum the transverse projection kills it. The source-free linearized Gauss constraint also removes the longitudinal electric field. This is a test of the proposed identification of the smooth links with the weak-field gauge potential. Emergence from a different, strongly fluctuating quantum state is outside its scope.

### A rank obstruction even without homogeneity

At the reference point the six traceless curvature matrices have Gram determinant $2601/16$ for the cover clock and $60047001/16$ for the jointly weighted cube clock, with the original generator normalizations. Direct SymPy contractions give both. By continuity the curvature map on two-vectors stays injective in an open neighbourhood for each model.

Consequently, a flat traceless pullback there has $\wedge^2 d\phi=0$, so its Jacobian has rank at most one. At the origin the three real off-diagonal components of $2F$ read off the three spatial minors. The three imaginary components are minus the pairwise sums of the time-space minors. Lean proves their vanishing forces every minor to vanish, and hence all nonzero response components share one spacetime covector modulo frame change. This is stronger than counting the generators of holonomy.

There is a separate lattice dimension bound. On a connected periodic four-dimensional lattice with $V$ sites there are $4V$ site parameters. Even allowing $8V$ extra SU(3) frame parameters, the resulting smooth map has at most $12V$ inputs for $32V$ link coordinates. Its image cannot contain an open set. This off-shell bound does not assert that a physical theory must populate every link configuration.

## 3. A symmetry obstruction and a local escape

At a fully permutation-symmetric background, an equivariant linear response to any one component of a direction triplet is invariant under swapping the other two. For a scalar input it is invariant under all swaps. On the real part of the output consider the alternating functional

$$
C(M)=M_{12}+M_{23}+M_{31}-M_{21}-M_{32}-M_{13}.
$$

It changes sign under every transposition, so it vanishes on every such derivative and its real span. The real skew matrix with forward cyclic entries $+1$ and reverse entries $-1$ has $C=6$. This rules out full linear response for a single unmarked equivariant output in the natural permutation frame, even using many scalar or triplet inputs. An orientation-sensitive input or a physical bond direction changes the symmetry hypothesis.

### Reference path used for the test

Mark the spatial direction of the bond as the first bit. Other bonds use cyclic relabellings. Keep $t=1/4$ throughout. The following spatial rows are in units of $1/4$. Traverse them forward and then retrace the fixed reference in reverse. Each step uses exactly the original polar link.

| Station | Marked | Second | Third |
|---|---:|---:|---:|
| 0 | 0 | 0 | 0 |
| 1 | 4 | −4 | −4 |
| 2 | 1 | 4 | 4 |
| 3 | 1 | 3 | 3 |
| 4 | −4 | 1 | 1 |
| 5 | 2 | 4 | 4 |

The unperturbed ten-step product is the identity. Vary the outward points only, in actual parameter units. Use $(1,0,0)$ at stations 1 and 3, $(0,1,1)$ at 1, 2 and 3, and $(0,1,-1)$ at 1 through 4. The nine control directions respect the residual interchange of the two spectator axes. These offsets are independent for each bond. I selected the baseline and columns by a numerical search for good conditioning, then certified this specific example. There is no selection theorem for the path.

### Certificate and physical interpretation

Let $K_i=U(0)^\dagger\partial_i U$ for the composite transport. Use real coordinates consisting of imaginary diagonals followed by the real and imaginary parts of upper entries 12, 13, 23. [The ball calculation](scripts/airy_bond_certificate.py) encloses the determinant of the nine rows in

$$
6.588141903139 < \det J < 6.588141903143.
$$

Every squared singular value of this coordinate Jacobian is strictly between $2/5$ and $9$. These numerical bounds refer to the stated coordinates. The Frobenius metric doubles the weights of the upper off-diagonal coordinates. By the inverse function theorem the composite path provides a local chart around the identity in U(3). This result concerns an open neighbourhood. It gives no global chart or bound on the chart's full radius.

The certificate uses real and complex balls, including the rotation functions. For each polar input $M$, the smallest singular value exceeds $1/4$ by positive leading minors of $M^\dagger M-I/16$. Positive-root Newton iterations commute with the exact Gram matrix. The scalar inequality $|y-\sqrt x|^2\le|y^2-x|$ for positive iterates bounds the remaining error from the final Frobenius residual. The derivative solves $H\,dH+dH\,H=d(M^\dagger M)$ for $H=(M^\dagger M)^{1/2}$, then $dQ=(dM-Q\,dH)H^{-1}$. The proof of the analytic error bound is separate from the execution of interval arithmetic. The same enclosure was reproduced at 1536 and 2048 bits.

The phase derivative of the first control is between 0.136073450218 and 0.136073450222. Imposing $\det U=1$ therefore fixes one variable locally and leaves eight independent traceless directions. One possible *added* interaction is $1-\mathrm{Re}(\bar\xi\det U)$ with a supplied parallel sign line $\xi$ as in the [CSpec orientation construction](CAUSAL_CSPEC_DETERMINANT_CHIRALITY.md). On a trivialized patch take $\xi=1$. Acting on the alternating three-particle state by $U^{\otimes3}$ multiplies it by $\det U$. The penalty has rank-one Hessian in these variables. Exact SU(3) restriction requires a constraint or an appropriate limit. The original sign law on permutations by itself fixes no continuous determinant.

### Why independently moving the stations fails

Let $R$ map controls to a Frobenius orthonormal basis of link tangents. A colour-isotropic mobility at the identity without further colour markers is scalar on the traceless sector, since that real adjoint representation is irreducible. The four variations odd under swapping the two spectator axes are traceless. Their image is exactly the four-dimensional odd subspace, since the swap has eigenvalue multiplicities 2 and 1 on the triplet. Each station has just one odd input. Even if the three variables within each station interact, independent stations give diagonal covariance $D$ on the odd inputs.

On this square odd block isotropy requires $R D R^T=cI$, $c>0$. Then $D(R^T R)=cI$ so the odd columns must be orthogonal. The certified inner product of the first two is between −1.034158030783 and −1.034158030779. This rules out every positive independent-station choice for this background. It also rules out assigning the same kinetic energy to each control. It does not exclude correlations between stations. The determinant restriction, which is even under the swap, leaves the odd obstruction unchanged.

## 4. Testing a coherent plaquette interaction

Extend the project's [pinned walker](PACKET_LINK_DIAMOND.md) to three colours and a ring of $m=40$ elementary steps, ten per bond. The Hilbert space at each position is a moving triplet and its stationary conjugate. Use the energy

$$
\sum_{j=0}^{m-1}\|\psi_{j+1}-(U_j\otimes I)\psi_j\|^2+
\|(I-|\beta\rangle\langle\beta|)\psi_0\|^2,\qquad
\beta=\sum_{a=1}^3 |a,\bar a\rangle/\sqrt3.
$$

The unit rates, the coherence around the whole face and the pin are hypotheses. Change frames along a spanning path to put the full product $W$ on one edge. At $W=I$ the normalized ground vector is constant $\beta/\sqrt m$, unique because the pin removes the other constant vectors. In this finite calculation the next eigenvalue is approximately 0.00510278.

For $W=I+\epsilon K+O(\epsilon^2)$ the first-order residual vectors on the $m$ edges sum to $-(K\otimes I)\beta/\sqrt m$. The sum of squared norms is minimized when the residuals are equal. The required differences can be integrated around the ring with the base correction zero. Any normalization correction along the constant ground vector leaves the residuals unchanged. Taking the quadratic variation of the simple ground eigenvalue gives

$$
E_0 = \epsilon^2 \|K\|_F^2/(3m^2)+O(\epsilon^3).
$$

This argument works without conjugate pairing of three eigenphases. It does not extend the previous SU(2) all-angle formula. Lean checks the scalar variance identity used in the lower bound. A separate perturbation solve on the 360-dimensional Hamiltonian reproduces the entire nine-variable coefficient matrix $J^\top J/(3m^2)$ in Frobenius coordinates to relative error below $10^{-12}$. Twelve prescribed nearby SU(3) links were reconstructed by solving for the internal controls. Full microscopic rings and their one-twist reductions agreed within $2\times10^{-14}$ on the two lowest energies. These inverse solves test controllability only.

### Free-field check

The same quadratic cost on temporal plaquettes supplies the cross terms missing from independent inertia. This is an assumed spacetime action. The static spectrum of one walker alone does not imply real-time field dynamics. In the linearized action let $d_j=e^{ip_j}-1$. The spatial curl has squared symbol

$$
C^\dagger C=\|d\|^2 I-dd^\dagger,\qquad \|d\|^2=4\sum_j\sin^2(p_j/2).
$$

With the same response matrix in the temporal term, a change to physical link variables cancels the coordinate metric. In temporal gauge imposing the linearized Gauss law removes one longitudinal direction per generator. The resulting generalized eigenproblem at nonzero momentum has 18 transverse modes for U(3), or 16 after determinant locking. Four sampled momenta reproduced the normalized eigenvalues to within $2\times10^{-12}$. An independent unit inertia on the coordinates produces a strongly split spectrum.

This is the expected free lattice field expressed in new coordinates. It does not supply a gauge-invariant quantum measure, interacting continuum limit, mass gap, dynamical matter or a physical value of the coupling. An independent temporal link or a Gauss constraint still has to be provided. Treating the enumeration of births as that link would encounter the consistency condition in §1.

## 5. Can the required unitary actually be transported?

Directly multiplying the ten unnormalized frame overlaps on the reference return gives eigenvalues approximately 0.003022, 0.003244 and 0.018908. For successive projections the largest possible probability of staying in all selected sectors is 0.000358, or 0.036%. Postselection is not a lossless implementation.

One conditional implementation uses [adiabatic transfer between degenerate manifolds](https://arxiv.org/abs/quant-ph/0412086). For the actual overlap $M=Q_t^\dagger Q_s$, take three triplet registers and a prescribed two-pulse Hamiltonian

$$
H(\theta)=
\begin{pmatrix}
0&\sin\theta\,M^\dagger&0\\
\sin\theta\,M&0&-\cos\theta\,I\\
0&-\cos\theta\,I&0
\end{pmatrix}.
$$

If $M v=\sigma u$ is a singular pair, its normalized dark state is $(\cos\theta\,v,0,\sigma\sin\theta\,u)/r$, $r^2=\cos^2\theta+\sigma^2\sin^2\theta$. It moves from $v$ to $u$ without an internal dynamical or Berry phase. The gap to the bright pair is $r\ge\sigma>0$. Thus the limiting map is the polar factor. No singular vectors need to be supplied to the Hamiltonian.

For a linear sweep over duration $T$ in unit coupling and $\hbar=1$, the channel error including leakage is at most $\pi/(T\sigma^2)$. In the variable $\theta$ the small parameter is $\pi/(2T)$. The derivative of the dark state is $H$ applied to the middle state multiplied by $-\sigma/r^3$. Integrating the exact propagator by parts bounds the error by the small parameter times the two endpoint norms and the total variation of this coefficient. Its magnitude grows monotonically from $\sigma$ to $1/\sigma^2$, giving the stated bound. Orthogonality of the channels allows the worst singular value.

A separate smooth trial uses $s=t/T$, $\phi=(\pi/2)(10s^3-15s^4+6s^5)$ and $\theta=\operatorname{atan2}(\sin\phi,0.5\cos\phi)$. At $T=128$ the worst one-step isometry error went from 0.136 for the linear sweep to 0.00262. At $T=256$ the smooth trial reached 0.000303. A direct nine-state ODE on the smallest-overlap step checked the linear-sweep reduction. These are numerical checks. The transfer time is per microstep and errors can accumulate. The pulse implementation and static pin calculation are distinct tests. No joint many-walker adiabatic bound was established.

## 6. Tests that still break the repair

- **Unmarked symmetry.** Removing the physical axis from the above linear construction brings back the alternating obstruction. The old two-dimensional chirality carrier is also not invariant under general triplet mixing.
- **Shrinking paths.** Multiplying the reference spatial offsets by $1/64$ drops the smallest singular value of the response from 0.633 to about $1.7\times10^{-5}$ with the derivative controls kept in the same units. At zero reference size all variations are pure frame changes. For a bounded number of substeps confined within $O(a)$ of the common endpoint, a closed product differs from identity only by $O(a^2)$. That cannot generate a generic order-$a$ link variation. Fixed internal excursions are a substantive assumption.
- **Clock dependence.** At zero clock all frames are real and the measured differential rank falls to three. With bounded offsets and an unbounded common exponent parameter $t$, the one-bit factors approach $\exp(t i\sigma_x)$ uniformly to $O(1/|t|)$ and their spatial derivatives are $O(1/|t|)$. This follows by expanding $r=\sqrt{t^2+x^2}$ in the sine-cosine formula. The bond response therefore also loses uniform invertibility at large $|t|$. The successful fixed phase of 1/4 cannot simply be assigned to every value of a running physical clock.
- **Selection.** The constructed map is locally invertible. Arbitrary nearby links can be encoded precisely because the model supplies independent internal variables of matching dimension. To improve on this, a microscopic law must generate these variations and their correlations without receiving a desired link as input. The useful observable is the transverse quadratic response about an independently selected flat sector, including its scaling as the cutoff changes.

## 7. Reproduction and scope

The new files are additive. Use the UnifiedTheory dependency cache for Lean 4.28.0. The numerical runner uses Python 3, NumPy, SciPy, SymPy and python-flint. The original `airy_colour.py` supplies the same band and rotations.

```sh
lake env lean -o .lake/build/lib/lean/UnifiedTheory/Audit/AiryClockAttack.olean UnifiedTheory/Audit/AiryClockAttack.lean
lake env lean scripts/CheckAiryClockAttack.lean
python3 -W error scripts/airy_bond_certificate.py > /tmp/bond.json
python3 -W error scripts/airy_clock_attack.py > /tmp/attack.json
```

[Thirteen focused Lean checks](scripts/CheckAiryClockAttack.lean) cover the source and current, first-order circulation identity, flatness minors and column factorization, the swap obstruction, and finite algebra used in the kinetic and ring tests. They do not formalize the smooth connection, interval arithmetic, adiabatic argument or spectrum. The [ball certificate](data/airy_bond_certificate.json) is separate from the [exact and numerical diagnostics](data/airy_clock_attack.json) computed by [the test runner](scripts/airy_clock_attack.py). Floating-point residuals vary by environment.

