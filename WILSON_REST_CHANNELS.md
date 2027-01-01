# An open interval in one even-spin channel tests the entire mass gap

24 December 2026 AST · Continuum argument for review · [Two-shell calculation](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/sign/thermal_spin.md) · [Translation support](../yang_mills_mass_gap/circle/plaquette_gap_20261211/ray_packets.md) · [Earlier shear threshold](../yang_mills_mass_gap/circle/plaquette_gap_20261211/threshold.md)

## 1. Result

Consider a nontrivial vacuum theory in $3+1$ dimensions with a separable positive-metric Hilbert space, a strongly continuous positive-energy representation of the Poincaré group, forward-cone spectrum, a unique translation-invariant vacuum, and local Poincaré covariant von Neumann algebras. Use the bosonic observable space with integer spins. Assume cyclicity of the vacuum in every double cone. When using parity and charge conjugation, assume they are commuting unitary involutions preserving the vacuum and acting on the net, parity implementing spatial inversion on the Poincaré representation and internal charge conjugation commuting with that representation. Omit either label if absent. These are hypotheses on a reconstructed theory.

Let $m$ be the lower edge of the energy spectrum orthogonal to the vacuum. Let $\Sigma_{J^{++}}$ be the closed relative support in $0<M<\infty$ of **timelike invariant mass** in rest spin $J$, positive parity and positive charge parity. Use every state in the specified sector, including continuous spectrum. Ordinary angular momentum about a fixed spatial origin includes orbital motion of the center of mass. The spin here refers to the massive little group.

**Claim for review.** For each even integer $J\ge0$,
$$
             \boxed{\quad (2m,\infty)\ \subset\ \Sigma_{J^{++}} .\quad}     \tag{1}
$$
For **every** integer $J\ge0$ the inclusion holds with $(4m,\infty)$. If parity and charge are left unrestricted, the latter interval can be improved to $(3m,\infty)$, and to $(2m,\infty)$ when $m$ is not an isolated positive mass at the bottom. In particular a positive mass interval $(a,b)$ disjoint from just one of the even-spin supports implies $m\ge b/2$. An isolated positive mass in such a sector, isolated from that sector's **whole** spectrum, also suffices. A peak in a single chosen correlator does not show isolation.

In the scalar channel put $m_s=\inf\Sigma_{0^{++}}$. We obtain $m\le m_s\le2m$. We also give a test at one Euclidean time by moments of a single generic local scalar in §§6–7. The construction allows any preassigned open double cone centered at the origin. One may instead use a countable complete family with a positive sum.

This extends the *support* part of the earlier two-shell argument to a setting without a stress trace threshold, a dilation identity, a density in mass or isolated particle states. That argument under additional hypotheses also gives a pointwise multiplicity statement. We make **no claim about absolute continuity or pointwise multiplicities in mass**. The present construction uses a single shell in the relative coordinate with a radial phase. Exchange of identical packets has to be included.

For Yang–Mills, reconstruction and a genuine empty interval or a strictly positive moment bound are open inputs here. The assertions below concern the limiting relativistic theory. They do not assign a spin to arbitrary finite cubic-lattice states.

## 2. Smooth sources and the rest form

Use the convention $U(t,\mathbf x)=\exp(iHt-i\mathbf P\cdot\mathbf x)$. A bounded local operator may be smoothed in a small compact neighborhood of the identity of the Poincaré group. The resulting operator is local in a slightly larger region and smooth in norm since differentiation acts on the smearing function. We also use a Schwartz smearing of its translations with a smooth compactly supported transfer multiplier. This multiplies the vacuum vector by the corresponding function of $P=(H,\mathbf P)$. Matrix elements between spectral sets vanish when the difference of the sets misses the support of the multiplier, by the two translation spectral resolutions. We call the support a transfer set. Products have transfer in the sum of their transfer sets. These statements can be proved first on bounded spectral sets and then by exhaustion.

Write $A(\mathbf x)=U(0,\mathbf x)A U(0,\mathbf x)^*$. For two such smeared operators,
$$
             \|[A(\mathbf x),B(\mathbf y)]\|
                       \le C_N(1+|\mathbf x-\mathbf y|)^{-N}          \tag{2}
$$
for all $N$. Locality kills the part where both translation parameters have spacetime norm at most one eighth the separation, up to a fixed margin. The Schwartz tails give the estimate. In this note the packet inputs have compact transfer strictly inside the future timelike cone, so $A^*\Omega=0$.

We use the following physical representation facts, giving details to clarify the regularity required. On the timelike part use velocity $\mathbf v=\mathbf P/M$, $v^0=\sqrt{1+|\mathbf v|^2}$ and $M=(P^2)^{1/2}$. The timelike space has the model
$$
             L^2(d^3v/v^0;\mathcal K),\qquad P^\mu=v^\mu M ,
$$
with a positive mass operator on $\mathcal K$ commuting with the rest rotations. This follows from [the imprimitivity theorem](https://www.math.ucla.edu/~vsv/mackey.pdf#page=6) applied to the Lorentz action on the unit hyperboloid and the spectral projections of velocity. The projections of invariant mass commute with this system and hence are projections on its little-group representation. With rotation-free boosts $L_v$, Lorentz transformations between the fibers act by the rotations $L_{\Lambda v}^{-1}\Lambda L_v$. In particular spatial rotations act by rotation of the argument and the fixed representation on $\mathcal K$. Parity acts by $\mathbf v\mapsto-\mathbf v$ with its rest action, and charge conjugation acts fiberwise. This version of the [velocity representation](https://arxiv.org/abs/hep-th/9904053) does not require a simple mass spectrum.

Two details of this model will be used.

* On a compact velocity patch, vectors smooth for the Lorentz group have continuous sections, with any prescribed number of continuous derivatives controlled by finitely many group derivatives in Hilbert norm. Indeed lift a section locally to the Lorentz group by $\widetilde z(L_v r)=D(r)^{-1} z(v)$, $r\in SO(3)$ and $D$ the rest representation. Left translation gives the group action. On compact patches the infinitesimal translation operators of the group action span the tangent space with smooth coefficients. Hilbert-valued Sobolev estimates on the group give the assertion, using normalized Haar on the compact fiber. Compact mass projections commute with this argument.
* Smooth local vectors from any fixed double cone approximate any Poincaré-smooth vector to arbitrary fixed order in these norms. First mollify the target by a smooth compact group convolution near the identity. Approximate the unsmoothed vector in Hilbert norm by operators from a smaller concentric double cone on the vacuum. Apply the same convolution to the operators. At fixed convolution all needed derivatives cost bounded constants times the original Hilbert error. One can take the convolution on the whole Poincaré group for full norm smoothness of the operators, keeping the support inside the prescribed cone. Compact group projections preserve the approximation on rotation and parity invariant regions.

The spatial projection of the nonvacuum translation spectrum is absolutely continuous. In the timelike space this follows by changing $\mathbf v$ to $\mathbf p=M\mathbf v$ after the spectral resolution in mass. For the punctured null orbit the same transitive imprimitivity theorem gives the orbit measure proportional to $d^3p/|\mathbf p|$, with arbitrary fiber. Consequently the vacuum cluster property for bounded operators translated to large spatial separation at equal time follows by the Riemann–Lebesgue lemma.

For positive-transfer sources define
$$
 \mathcal R_{\mathbf p}(A,B)=
     \int_{\mathbb R^3} e^{i\mathbf p\cdot\mathbf z}
                    \langle A\Omega,B(\mathbf z)\Omega\rangle\,d^3z .
                                                                    \tag{3}
$$
Here inner products are linear in the second slot. The integral converges with all polynomial weights by (2), because the vacuum expectation equals that of the commutator with $A^*$. It is $(2\pi)^3$ times the density of the spatial projection at $\mathbf p$.

For sections $a,b$ with masses in a compact interval inside $(0,\infty)$ the formula is, using a direct integral on $\mathcal K$ with any maximal spectral measure $\lambda$ for mass,
$$
 \mathcal R_{\mathbf p}(A,B)=(2\pi)^3
  \int\frac{\langle a(M,\mathbf p/M),b(M,\mathbf p/M)\rangle_M}
             {M^3\sqrt{1+|\mathbf p/M|^2}}\,d\lambda(M).             \tag{4}
$$
The formula holds at every momentum for the smooth vectors used here. For precision, evaluation at the mass-dependent velocity is continuous into $L^2(d\lambda)$ on compact momentum patches. Apply local Sobolev bounds in velocity in each mass fiber first, then integrate their squares in $M$. The needed integrated derivatives are bounded by the group estimates above. One further derivative gives continuity in $\mathbf p$ by the same argument. This proves (4) by change of variables and continuity. In particular $\mathcal R_{0}$ is the rest-vector inner product weighted by $(2\pi)^3 M^{-3}$. It sees all mass types. At rest the energy transfer of the source is its invariant mass on the vacuum.

## 3. Selecting the inputs

If two positive momenta are in the translation support, so is their sum. Indeed choose bounded local sources with Schwartz translation filters in arbitrarily small neighborhoods of the two momenta and nonzero vacuum vectors, using cyclicity. Separate them spatially. The squared norm of their product on the vacuum tends to the product of the squared norms by (2) and clustering. The transfer of the product is in the sum of the neighborhoods. Close the support. This argument also works for nonzero null momenta. In particular when $m=0$ there is a punctured null orbit in the support, either directly or by boosting momenta of masses tending to zero to fixed nonzero spatial momentum and closing. Sums of two such momenta give every future timelike momentum. **Support** on the cone does not require a null eigenstate.

Here is the source preparation for any mass $\mu>0$ in the support of one irrep of spin $s$, parity $\epsilon$ and charge $\gamma$, and any $k\ge0$. Let $E=\sqrt{\mu^2+k^2}$. Fix an arbitrarily small open interval about $E$ and a narrow annulus about spatial radius $k$ (a ball at zero). Shrink both so the transfer region lies strictly inside the future timelike cone. One can choose a finite multiplet $A_\alpha$ transforming by spin $s$ under spatial rotations with the given parity and charge, with transfer in that region, such that
$$
   [\mathcal R_{k\mathbf n}(A_\alpha,A_\beta)]_{\alpha,\beta}
                         \succeq c I,\qquad \mathbf n\in S^2            \tag{5}
$$
for some $c>0$.

To see this, take an orthonormal copy of the spin in the rest mass projection on a sufficiently small interval about $\mu$. The interval has nonzero projection in that type by the support assumption, and compact-group decomposition gives such a copy. Multiply its sections by a smooth radial compact velocity cutoff equal to one at the required velocities. This finite family is smooth under the full Poincaré group, since masses and velocities are bounded, the spin is fixed and the boosts are smooth. Choose a smooth rotation- and parity-invariant transfer cutoff supported in the chosen region and one at all momenta of radius $k$ in the smaller mass interval. By (4) the filtered ideal family satisfies (5), uniformly in direction. Approximate the unfiltered family in the smooth vector norms by localized operators, project the list to intertwine rotations and the two signs by compact averaging, and apply the transfer cutoff. Evaluation in (4) is continuous uniformly on this sphere, so strict positivity persists. The operator multiplet intertwines exactly. This argument uses integrated mass in an open interval, with no assumption on individual mass fibers.

When a mass belongs to the total support without a specified spin and signs, every open neighborhood meets the support of at least one type by countable compact-group decomposition. Thus the preparation can use arbitrarily small changes of the input masses.

## 4. A relative shell at prescribed invariant mass

Use two multiplets from §3, with input masses $\mu_1,\mu_2>0$ and a common radial momentum $k$. We use either of the following settings.

* **Separated energies.** $\mu_1>\mu_2$, with the transfer energy of every first operator strictly greater than that of every second operator. Write the multiplets $A,B$ in this order.
* **Identical inputs.** $m>0$ and $A=B$ as multiplets. The full width of the transfer energy window is less than $m$.

In both cases the target rest energy is
$$
            W=\sqrt{\mu_1^2+k^2}+\sqrt{\mu_2^2+k^2}.
$$
Only an arbitrarily small open interval containing $W$ is tested at a time. Keep the sum of the energy windows strictly in it. For smooth tensor profiles $\phi_{\alpha\beta}$ supported in $1<|\mathbf X|<2$ use the bounded operators
$$
 C_R(\phi)=R^{-3/2}\sum_{\alpha,\beta}
      \int d^3x\, e^{ik|\mathbf x|}\phi_{\alpha\beta}(\mathbf x/R)
                              A_\alpha(\mathbf x)B_\beta .
$$
Their transfers are in a compact future timelike set. For each finite $R$ they have all the smoothness and almost locality needed in (3)–(4). In particular the full operator, including the spatial integral, is translated when computing (3).

In the first setting we claim the limit of $\mathcal R_0(C_R(\phi),C_R(\psi))$ equals
$$
 \mathcal I(\phi,\psi)
   =\int d^3X\,\langle \phi(\mathbf X),
       (K_A(k\mathbf n)\otimes K_B(-k\mathbf n))\psi(\mathbf X)\rangle,
       \qquad \mathbf n=\mathbf X/|\mathbf X| ,                         \tag{6}
$$
where $K_A,K_B$ are the matrices in (5). In the second setting the limit is
$$
           \mathcal I(\phi,\psi)+\mathcal I(\phi,\mathcal S\psi),
       \qquad
       (\mathcal S\psi)_{\alpha\beta}(\mathbf X)
                            =\psi_{\beta\alpha}(-\mathbf X).             \tag{7}
$$

### Direct term

Suppress indices and write $A',B'$ for the second occurrence. The vacuum matrix element before integrating profiles is
$$
 \langle B^* A(\mathbf x)^* A'(\mathbf x'+\mathbf z)
                                          B'(\mathbf z)\rangle .
$$
Replace the middle two operators by their commutator. The remaining term has $A(\mathbf x)^*B'(\mathbf z)\Omega$ on the right. This vanishes for separated energies by its strictly negative transfer. For identical inputs this vector is a vacuum multiple by the energy width and the gap. We handle that term below.

Put $\mathbf r=\mathbf x'+\mathbf z-\mathbf x$, $\mathbf s=\mathbf z$. When $|\mathbf r|\ge R/3$ use (2) on the middle commutator. At each $\mathbf x,\mathbf x'$ the integral in $\mathbf z$ then costs $O_N(R^{3-N})$ for every $N$, enough after the spatial integrations. When $|\mathbf r|<R/3$ both middle operators are far from $B^*$ at zero. Commute $B^*$ to their right and replace $B^*B'(\mathbf s)$ on the vacuum by its commutator. The error is rapidly decreasing in $R$ after integration since $|\mathbf s|\le5R$ there. The two commutators now give the integrable majorant
$$
              C_N(1+|\mathbf r|)^{-N}(1+|\mathbf s|)^{-N}.
$$

Change variables to $\mathbf X=\mathbf x/R,\mathbf r,\mathbf s$. The Jacobian cancels $R^{-3}$. At fixed $\mathbf X,\mathbf r,\mathbf s$ in the integral the commutator groups separate spatially as $R\to\infty$, so their vacuum expectation factors in the limit. The profile and phase on the right tend, after including the left phase, to
$$
             e^{ik\mathbf n\cdot(\mathbf r-\mathbf s)}\psi(\mathbf X)
$$
because $\mathbf x'=\mathbf x+\mathbf r-\mathbf s$. Dominated convergence and (3) yield (6).

### Exchange

In the identical case the additional term is exactly
$$
       \langle B^* A'(\mathbf x'+\mathbf z)\rangle
                    \langle A(\mathbf x)^* B'(\mathbf z)\rangle .
$$
Use $\mathbf r=\mathbf x'+\mathbf z$, $\mathbf s=\mathbf z-\mathbf x$. The two vacuum pairings are rapidly decreasing in these variables by (2) and positive transfer. Now $\mathbf x'=-\mathbf x+\mathbf r-\mathbf s$. The limiting phase has opposite sign and the ket profile is evaluated at $-\mathbf X$. The first pairing uses $K_B(-k\mathbf n)$ on the indices of $B,A'$ and the second $K_A(k\mathbf n)$ on those of $A,B'$. This proves (7). In particular the exchange term **doubles** the direct term on the symmetric subspace and cancels it on the antisymmetric subspace.

## 5. Spin, signs and absence of holes

By (5) the limiting direct form is strictly positive for every nonzero profile. In the identical case restrict to $\mathcal S=1$. Every fixed finite list of linearly independent profiles then has a positive definite rest Gram matrix for all sufficiently large $R$. The map to the rest space intertwines rotations and both discrete symmetries, by the radial phase and equivariance of the sources. Its image has rest masses in the chosen interval about $W$. Thus any representation carried by a finite-dimensional allowed profile space occurs in that interval.

For clarity let $\mathcal H_s$ denote the degree-$s$ spherical harmonics representation of $SO(3)$. Use a fixed nonzero smooth radial profile, an internal tensor in $\mathcal H_{s_1}\otimes\mathcal H_{s_2}$ and an angular profile in $\mathcal H_L$. The resulting parity is $\epsilon_1\epsilon_2(-1)^L$ and charge is $\gamma_1\gamma_2$. Use the usual angular addition rule, in which $\mathcal H_a\otimes\mathcal H_b$ contains the spins $|a-b|,\ldots,a+b$. It follows directly by multiplying the two weight lists $\sum_{j=-a}^a z^j$ and $\sum_{j=-b}^b z^j$ and subtracting successive irreducible lists.

* If $m>0$ is isolated in the mass support, there is a spin $s$ with a definite pair of signs in the nonzero projection at $m$. In the identical construction take the invariant tensor of $\mathcal H_s\otimes\mathcal H_s$, symmetric for integer $s$ by the real spherical harmonics model. With $L=J$ even this is an allowed symmetric profile, with both signs positive. Varying $k$ reaches every $W>2m$.
* If $m>0$ is not isolated, take distinct masses decreasing to $m$ in specified types. Such a sequence also exists at $m=0$ by §3. Pass to a subsequence with the same two signs and the same spin modulo two. For $W>2m$ take two of these with $\mu_1+\mu_2<W$. There is a positive $k$ giving exactly $W$, with distinct energies. Keep internal spin $S=s_1+s_2$ and take $L=S+J$. For even $J$ the orbital degree is even, both signs are positive and spin $J$ occurs. With unrestricted signs the same argument works for any $J$.
* For $W>4m$, use the now established spins $2^{++}$ and $0^{++}$ at distinct masses above $2m$ with sum below $W$. For odd $J\ge1$ take $L=J+1$. The angular addition rule gives spin $J$ and the two positive signs. For unrestricted signs and $W>3m$ in the isolated case use one mass $m$ and the other just above $2m$, for example of spin zero, and choose $L=S+J$.

This proves (1) and its variants. Indeed the output has nonzero projection in **every** open neighborhood of the prescribed mass. No limiting vector at exactly that mass is asserted. By using any finite number of independent radial profiles the same proof gives infinite rank of the indicated rest projection in every such open interval, with the rank allowed to come from different masses.

The factor two in the scalar comparison is sharp under these assumptions. For example a free massive scalar with the field sign taken as charge parity has a charge-odd one-particle space, and the even scalar spectrum starts at twice its mass.

## 6. A generic local scalar and its zero-momentum measurement

Fix any open double cone about zero invariant under rotations and parity. Use the real space of bounded self-adjoint scalar operators $A$ in that local algebra with even parity and charge and norm-smooth Poincaré orbit. This is a Fréchet space with seminorms given by the operator norm and all group derivatives at the identity. Indeed a Cauchy sequence has all orbit derivatives converging uniformly on compact group patches by covariance and the smooth change of frames. The limits are the derivatives of the limiting orbit by integration on coordinate segments. Local membership and the symmetry constraints are closed in norm.

There is a residual set of such $A$ whose rest vector has mass support exactly $\Sigma_{0^{++}}$ on $M>0$. To see this, take any rational open interval $I$ with compact closure inside $(0,\infty)$ meeting the support. Evaluation of the timelike part of $A\Omega$ at velocity zero after restriction to $I$ is continuous in the above topology by §2. It takes values in the scalar rest sector, since the origin in velocity is fixed by rotations and inversion. It is nonzero for some operator by the smooth local approximation of a radial target section with nonzero value there. Projection to the invariant operators leaves this target unchanged. Initially the approximating operator may be complex. Its real or imaginary self-adjoint part must have nonzero evaluation by linearity. The kernel of this nonzero continuous real-linear map is a proper closed subspace, so its complement is open dense. Apply the Baire theorem to the countable intersection. The reverse inclusion in the specified support holds automatically.

**Meaning of the rest measurement.** Let $\dot A=i[H,A]$, a bounded operator by norm smoothness, and let $\varphi_\varepsilon(\mathbf p)$ be a nonnegative smooth probability density supported on $|\mathbf p|\le\varepsilon$. For $t>0$ define
$$
 J_A(t)=(2\pi)^3\lim_{\varepsilon\downarrow0}
    \langle \dot A\Omega,e^{-tH}\varphi_\varepsilon(\mathbf P)
                                    \dot A\Omega\rangle .
$$
This is the Euclidean two-point function at zero spatial momentum with one time derivative on each vacuum vector. It can also be read by taking the second derivative of the positive-time correlation at a momentum resolution $\varepsilon$ before removing that resolution. One obtains
$$
    J_A(t)=\int_{(0,\infty)}e^{-tM}\,d\kappa_A(M),\qquad
    d\kappa_A(M)=(2\pi)^3 M^{-1}\|a(M,0)\|^2\,d\lambda(M).         \tag{8}
$$
Here $a$ is the timelike section for $A\Omega$. On every compact mass interval inside $(0,\infty)$ this follows from (4) and the multiplier $H^2$, with the same proof for a bounded restriction in mass.

To control the omitted parts observe that the spatial projection of the energy-weighted positive measure of $A\Omega$ has a bounded density. Its Fourier transform is half the vacuum expectation of
$$
                       [A,[H,A(\mathbf x)]] .
$$
Expanding gives the two opposite spatial Fourier phases, equal after integration by parity. This function is bounded and compactly supported since the derivative of the localized operator commutes at strict spacelike separation. Hence the density is bounded by Fourier inversion. At $M\le\delta$ and $|\mathbf p|\le\varepsilon$ the remaining multiplier $H e^{-tH}$ is at most $\delta+\varepsilon$. At $M\ge B$ it is at most $\sup_{x\ge B}x e^{-t x}$. These estimates justify (8) including the absence of a boundary contribution from a possible null orbit. The derivative also kills the vacuum. All positive-time derivatives of (8) exist. For generic $A$ its support on the positive mass line is precisely the scalar support of §1.

This conclusion need not hold for a given elementary field or one chosen Wilson loop. A deterministic version takes a countable list $A_i$ dense enough to meet the nonzero tests for every such rational $I$, for example from a dense set of local vacuum vectors followed by a countable family of approximate identities and symmetry projections. Use $J=\sum_i w_i J_{A_i}$ with all $w_i>0$ decreasing sufficiently fast that $\sum_i w_i J_{A_i}(1/n)<\infty$ for every positive integer $n$. One can take $w_i=2^{-i}/(1+\sum_{n=1}^i J_{A_i}(1/n))$. The support conclusion for (8) holds for this positive sum as well.

## 7. One Euclidean time and finite negative index

Use a generic scalar or the positive sum of §6. Fix any $t_0>0$. Set $s_j=(-1)^j J^{(j)}(t_0)$. For a positive open interval $(a,b)$, $0<a<b$, form the real symmetric matrices
$$
       Q_n(a,b)_{ij}
          =s_{i+j+2}-(a+b)s_{i+j+1}+ab\,s_{i+j},
                               \qquad 0\le i,j\le n.                \tag{9}
$$

**Gap criterion.** If the number of strictly negative eigenvalues of $Q_n(a,b)$ is bounded along any unbounded sequence of $n$, then $m\ge b/2$. Conversely if $m>0$, every $0<a<b<m$ works with zero negative eigenvalues. Thus the existence of one such interval characterizes a gap under the stated hypotheses.

In fact the supremum of the negative indices is the dimension of $L^2((a,b),d\kappa)$, including infinity. The form is integration of $|P(M)|^2(M-a)(M-b)$ against $e^{-t_0 M}d\kappa$, for polynomials of degree at most $n$. Restriction to $(a,b)$ is injective on every negative subspace. Conversely polynomials are dense in
$$
 L^2\big((1+M^2)e^{-t_0M}\,d\kappa\big).
$$
For an orthogonal function the transform of that function times the measure is analytic in $\Re z<t_0/2$ with kernel $e^{zM}$ by (8) and Cauchy–Schwarz. All derivatives at zero vanish. Uniqueness of the Fourier transform then gives zero. Given any finite number of independent directions inside $(a,b)$, choose orthonormal functions supported on compact subsets away from its endpoints. Their form is strictly negative definite. Approximate simultaneously in this weighted space. The finite matrix stays negative definite since the quadratic weight is controlled by $C(1+M^2)$. This proves the index assertion. The finite matrices are nested, so an unbounded subsequence suffices.

If $b>2m$, (1) yields infinitely many distinct support points inside $(a,b)$, forcing unbounded negative index. This proves the criterion. The same proof with weight $M$ gives
$$
 m_s=\inf_{n,c}\frac{\sum_{i,j=0}^n\bar c_i c_j s_{i+j+1}}
                           {\sum_{i,j=0}^n\bar c_i c_j s_{i+j}},
$$
where the denominator is required positive. The index test is useful because it even allows a finite number of distinct masses inside the tested interval. A computation at any finite maximum $n$ alone cannot establish the needed bound.


## 8. Ordinary local Euclidean measurements

If the aim is a lower bound on $m$, even the spatial integration and derivatives in (8) can be dropped. Write
$$
 B_A(t)=\langle (A-\langle A\rangle)\Omega,\,
                       e^{-tH}(A-\langle A\rangle)\Omega\rangle ,
 \qquad
 m_A=\inf\operatorname{supp}d\rho_A,
 \qquad B_A(t)=\int e^{-tE}\,d\rho_A(E).
$$
Here $A$ can be any of the generic scalars of §6. For a positive sum as in that section choose the weights also summable against $\|A_i\|^2$. Then
$$
                       m\le m_A\le m_s\le 2m.                      \tag{10}
$$
Indeed, if the rest evaluation on a compact positive mass interval is nonzero, continuity in velocity implies positive spectral weight in that interval at velocities arbitrarily close to zero. On the compact interval $E=M\sqrt{1+|\mathbf v|^2}$ is then uniformly close to $M$. The first inequality follows from vacuum subtraction and the positivity of the spectral measure. This reasoning also permits extra low-energy contributions, for example from the null orbit. One must use the **connected** two-point function.

Alternatively, for this ordinary measurement there is no need for operator smoothness if the available family of scalar vacuum vectors is total in the rotation-invariant, parity- and charge-even space modulo vacuum. A positive sum sees the infimum there. This space contains the radial velocity sections of every scalar rest mass restriction, proving the same upper bound. For an unrestricted total family the infimum is exactly $m$. To apply the total-family version to an OS reconstruction one must justify the claimed density in its Hilbert space. On a dense positive-time test space one can project test vectors by the compact symmetries and subtract their vacuum components.

The [equally spaced test](WILSON_SAMPLED_EDGE.md) gives another criterion using either (8) or (10). It uses a fixed sequence of Euclidean translates and allows a positive fraction of approximate linear relations in a prescribed quadratic form. The data need no resolution in spatial momentum in version (10).

## 9. Checks and scope

[WilsonRestChannels.lean](UnifiedTheory/Audit/WilsonRestChannels.lean) and its [axiom list](scripts/CheckWilsonRestChannels.lean) check the finite commutator and displacement identities, common radial momentum at a two-body energy, angular arithmetic, interval implication and finite atomic moment forms. These 20 lemmas do not formalize the analytic steps, spin decomposition or reconstruction. In particular, a finite matrix computation alone gives no proof of (1) or of a Yang–Mills gap.
