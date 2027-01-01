# Two tensor waves in a joint large-box and large-spin limit

On a periodic cube of side $L$, the free six-channel spin Hamiltonian in the
[holomorphic tensor construction](HOLOMORPHIC_TENSOR_PHASE.md) has a sequence
with two propagating tensor polarizations at every fixed nonzero rescaled
Fourier momentum. The wavelength, propagation time, and number of spins in
each block all grow together. The result below gives both a low-energy
spectral comparison counting multiplicities and states that follow the wave
for a box crossing. A density of energy levels alone would be insufficient
to identify that motion.

## The family and the result

Use the existing free parent, including its exchange, inactive-cell and
occupation guards. Set $U=g=\Gamma=1$, $V=L^3$, $d=6$, and choose

$$
 r=L^{-4},\qquad R=L^{32},\qquad M=L^8 .
$$

$R$ is the number of four-spin cells per block. Only the proof uses the
occupation cutoff $M$. The Hilbert space and Hamiltonian have their original
local capacity $R$. Unit lattice spacing and the slow clock of the parent
are used throughout. One unit of slow time requires $R^2$ units of microscopic
time. The powers above give simple sufficient bounds.

On the active symmetric blocks the generator in the slow clock is

$$
 H=R^2 D_R+F_R,\qquad D_R=(CB)^\dagger(CB).
$$

Here the product abbreviates the sum over constraint rows, $B$ are the
collective spin annihilators, and $C$ is the parent's divergence and scalar
constraint stencil. $F_R$ consists of the onsite $P^2/2+rQ^2/2$ terms, the
nearest-neighbor squared $Q$ differences with coefficient $1/2$, and the
onsite guards $5rN_x/(2R)+rN_x^3/R^2$. Let $F$ be the same unguarded wave
quadratic form in ordinary canonical oscillators. Let $P$ project onto the
Fock space over $\ker C$, with the orthogonal modes in their reference
annihilation vacuum. Define $H_{\rm ref}=PFP$ on $\operatorname{ran}P$,
including its additive vacuum energy.

1. For any fixed $A>0$, the ordered eigenvalues of $H$ and $H_{\rm ref}$
   differ by $O_A(L^{-5})$ whenever the lower of the two is at most $AV$,
   for sufficiently large $L$. Multiplicities are counted. The chosen
   exchange and inactive penalties of the parent put the other microscopic
   sectors at least $\Delta R^2$ above the ground energy in the slow clock.
2. For each fixed $m\in\mathbb Z^3\setminus\{0\}$ and either transverse
   traceless polarization, there are normalized spin states representing the
   free vacuum and a one-quantum excitation. Each follows its reference phase
   with a norm error $O_T(L^{-4})$ for $|t|\le TL$ at fixed $T$. Their
   relative frequency is

$$
 \omega_L(m)=\sqrt{L^{-4}+4\sum_{i=1}^3\sin^2(\pi m_i/L)},\qquad
 L\omega_L(m)\longrightarrow 2\pi |m|.
$$

   Any fixed finite superposition has the corresponding evolution by
   linearity. A superposition of opposite traveling momenta, or a packet
   with several momenta, checks relative phases without reference to the
   extensive ground-state phase.

## 1. Localizing the number of excitations

Write $N=\sum_x N_x$. The parent's exact onsite identity gives

$$
 F_R\ \ge\ r\sum_x N_x[1-N_x/R+(N_x/R)^2]+3rV
 \ \ge\ 3rN/4+3rV .
$$

In canonical variables $F\ge r(N+3V)$, which also holds on compression
because $P$ commutes with $N$. Only the quadratic wave terms change $N$,
and they change it by at most two. On input supported at $N\le s$ their
full-output operator norm is at most $CV(s+2)$, with $C$ independent of
$L$ and $R$. Each local creation or annihilation has norm at most
$\sqrt{s+1}$ there, and the cube has bounded degree. The guards are diagonal.
The same band bound holds on canonical compression.

Choose $\chi(N)=\cos\theta(N)$ and $\zeta(N)=\sin\theta(N)$, with
$\theta=0$ up to $M$, $\theta=\pi/2$ from $2M$ on, and Lipschitz constant
$\pi/(2M)$. For either generator the difference between its quadratic form
and the sum of its two localized forms has norm at most $CV/M$. Indeed,
an entry joining number sectors $n,n'$ gets multiplied in the difference
by $1-\cos(\theta(n)-\theta(n'))$. Only the two off-diagonal bands
$n'=n\pm2$ contribute, inside $[M-2,2M+2]$. Each block multiplier is
$O(M^{-2})$, and each band has norm at most the supremum of its block norms.
This argument leaves the large fast constraint term exactly unchanged.

Write $H^{\rm cut}$ for compression to $N\le2M$; use the same convention
for the reference. For each generator separately the min-max principle gives

$$
 \min\{\lambda_j^{\rm cut},3rM/4\}-CV/M
 \ \le\ \lambda_j\ \le\ \lambda_j^{\rm cut}.
$$

For the lower bound choose a vector in the lowest $j$ levels whose $\chi$
part is orthogonal to the first $j-1$ cutoff eigenvectors. Its $\zeta$ part
has energy at least $3rM/4$ times its squared norm. If the cutoff space
has fewer than $j$ dimensions, choose the vector with $\chi$ part zero.
Here $rM=L^4$ exceeds $AV$ for sufficiently large $L$, and $V/M=L^{-5}$.

## 2. Comparing the entire low spectrum

On $N\le 2M+4$, all local cuts are inactive. The exact finite-spin
similarity and polar isometry in equations (4)–(7) of the
[parent derivation](HOLOMORPHIC_TENSOR_PHASE.md) identify the canonical
physical subspace with $\ker D_R$ sector by sector. Write this isometry as
$I_R$ and its range projection as $P_R$. The diagonal similarity satisfies
$1\le S_R\le\exp[O(M^2/R)]$. Its formula
$I_R=S_RP(PS_R^2P)^{-1/2}$ on the physical domain gives
$\|I_R-P\|\le CM^2/R$, extending the isometry by zero on $1-P$.

At $k\ne0$ let $\ell=4\sum_i\sin^2(k_i/2)$. The nonzero one-particle
eigenvalues of $C^\dagger C$ are $2\ell,2\ell,4\ell,2\ell^2$.
At $k=0$ all six modes belong to the kernel. The least positive eigenvalue
on the whole box is bounded below by $c_0 L^{-4}$. The similarity gap bound
of the parent thus gives $R^2D_R\ge b(1-P_R)$ on the cutoff, for
$b=c_1R^2L^{-4}$ with $c_1>0$ independent of box size.

Set $B_*=C V(M+1)$ for a sufficiently large constant. On the number window
used here the full-output norms of $F$ and $F_R$ are at most $B_*$. The
guard contributes at most $C r(M/R+M^3/R^2)$. The collective spin amplitudes
differ from the canonical ones by the factor $\sqrt{1-j/R}$, with
$0\le j\le 2M+5$. Expanding each two-factor term gives

$$
 \|(F_R-F)\mathbf1_{N\le 2M+2}\|
 \le C V(M+1)^2/R+C r(M/R+M^3/R^2).
$$

In particular the two physical compressions, identified by $I_R$, have
operator difference at most $C V(M+1)^3/R$. This also bounds their
intertwining error with full output on $N\le2M$: the extra two output
sectors are covered by the same isometry estimate.

On the cutoff split the spin space into the kernel of $D_R$ and its
orthogonal complement. The off-diagonal blocks come only from $F_R$.
For a vector with components $x,y$ the cross term is bounded by
$2B_*\|x\|\|y\|\le(2B_*^2/b)\|x\|^2+(b/2)\|y\|^2$. The complement has
diagonal energy at least $b$, using $F_R\ge0$. Comparison from above
follows by using trial vectors entirely in the kernel. From below the
comparison operator is the kernel compression shifted down by
$2B_*^2/b$, direct summed with $b/2$ on the complement.

Combining these min-max inequalities and the two localization estimates
proves statement 1. There is room to apply them on either side of the
specified energy threshold because both $rM$ and $b$ dominate $AV$.
The three error orders are

$$
 V/M=L^{-5},\qquad VM^3/R=L^{-5},\qquad
 B_*^2/b=O(L^{-38}).
$$

The same comparison holds in translation sectors since all the constructions
commute with lattice translations. Six homogeneous oscillators remain and
have frequency $L^{-2}$. Counting low levels includes their excitations.

## 3. Following a physical wave for a crossing time

Diagonalizing $PFP$ gives two canonical oscillators with the displayed
frequency at every nonzero momentum. This follows from the two-dimensional
kernel of $C(k)$ and the scalar wave stiffness $(r+\ell)I$. The normal
reference vacua add only a constant. To verify the phase in the spin
dynamics, let $u$ be the reference ground vector or one normalized
one-quantum vector, of energy $E=O(V)$.

For every fixed integer $s\ge1$ one has
$\|(N+1)^s u\|\le C_s (V L^2)^s$. To see this, express $N$ in the
oscillator basis diagonalizing $PFP$, extended by the unchanged normal
oscillators. The coefficients of each mode's quadratic expression are
$O(L^2)$ because the smallest frequency is $L^{-2}$ and the largest
is bounded. Acting $s$ times on a vacuum or one-quantum state uses at
most $2s+1$ such quanta, and summing the mode bounds costs at most
$C_s V^s$. Thus the norm tail above $M-2$ is $O_s(L^{-3s})$.

Set $u_M=\chi u$. Then $\|u-u_M\|=O(L^{-12})$ using $s=4$, and
$\|(H_{\rm ref}-E)u_M\|=O(L^{-9})$. For the latter bound the single
commutator with $\chi$ costs $CV(M+1)/M$ on the number shell and acts
only on the tail. Put $w=I_Ru_M$ and correct its small coupling to fast
states by taking

$$
 z=-(R^2D_R)^+(1-P_R)F_R w,\qquad v=w+z .
$$

The superscript $+$ is the inverse on the positive spectrum and zero
on the kernel, taken sectorwise through $N=2M+2$. No inverse on an
uncontrolled high-occupation state is used. One has $\|z\|\le B_*/b$.
The fast part cancels the complement of $F_Rw$ exactly. The remaining
residual is $P_R(F_R-E)w+(F_R-E)z$, giving

$$
 \|(H-E)v\|\le C[L^{-9}+VM^3/R+(B_*+|E|)B_*/b]=O(L^{-5}).
$$

After normalization $v$ stays within $O(L^{-12}+M^2/R+B_*/b)$ of $u$
in the common occupation chart. Unitary evolution and integration of the
residual give $\|e^{-itH}v-e^{-itE}v\|\le |t|O(L^{-5})$ for the
normalized vector. This proves statement 2 even in a dense many-body
spectrum, without identifying a numerically nearest eigenvector as a
one-particle wave.

## 4. A bounded spin observable sees the line from the true ground state

Let $f$ be a real, unit-norm standing wave in either tensor polarization
at the chosen momentum, and set

$$
 Q_R(f)=\sum_{x,\alpha}f_{x,\alpha}(B_{x,\alpha}+B_{x,\alpha}^\dagger)/\sqrt2,
 \qquad O_R(f)=\sin(\sqrt{2\omega_L}\,Q_R(f)).
$$

This is a specified measurement of a collective spin quadrature with
$\|O_R(f)\|\le1$. Let $\Omega_H$ and $E_H$ be the actual normalized ground
state and ground energy. Let $\Pi_L$ be the spectral projector for
$|H-E_H-\omega_L|\le L^{-2}/3$. Then

$$
 \liminf_{L\to\infty}\|\Pi_L O_R(f)\Omega_H\|^2\ \ge\ e^{-1}.
$$

This is a lower bound on unnormalized transition strength. The measurement
is a spatial Fourier observable. Its bounded sine also has matrix elements
to higher odd oscillator levels.

**Ground state and frequency window.** The first reference gap is $L^{-2}$
from the homogeneous oscillators. Statement 1 thus gives a simple spin
ground state with gap $L^{-2}+O(L^{-5})$. The vacuum quasimode of section 3
is within $O(L^{-3})$ of it up to phase, by the residual estimate and the
spectral theorem. The one-quantum quasimode $v_f$ satisfies
$\|(1-\Pi_L)v_f\|=O(L^{-3})$ by the same argument, using
$|E_H-E_{\rm ref,0}|=O(L^{-5})$. This second estimate allows several
microscopic eigenvalues in the frequency window.

**Matrix element.** In the reference oscillator basis
$\sqrt{2\omega_L}Q(f)=b_f+b_f^\dagger$, hence
$\langle 1_f|\sin(b_f+b_f^\dagger)|0\rangle=e^{-1/2}$. To transfer this
identity, extend each collective spin lowering amplitude to unrestricted
Fock space by using $\sqrt{\max(1-j/R,0)}$ in its exact occupation formula.
The finite-capacity subspace is reducing and has the original matrix
elements. Since $|1-\sqrt{\max(1-j/R,0)}|\le j/R$ and
$\sum|f_{x,\alpha}|\le\sqrt{6V}$,

$$
 \|(Q_R(f)-Q(f))\psi\|\le C\sqrt V\,R^{-1}\|(N+1)^2\psi\|.
$$

The moment bound of section 3 with $s=2$ also holds on
$e^{i\tau\sqrt{2\omega_L}Q(f)}|0\rangle$, uniformly for $|\tau|\le1$.
Conjugation simply displaces the single reference annihilator $b_f$ by a
constant of modulus at most one in the same quadratic expression for $N$.
Integrating the difference of the two unitary evolutions generated by the
quadratures gives an error bounded by $C\sqrt{\omega_L V}\,L^{10}/R=o(1)$.
Taking the difference of the two exponentials gives the same conclusion
for the sine. The vector estimates of section 3, ground-state selection,
and boundedness of the probe now give
$|\langle v_f,O_R(f)\Omega_H\rangle|\to e^{-1/2}$. Projecting $v_f$ into
the frequency window changes this limit by zero. Cauchy–Schwarz proves
the transition-strength bound.

### Resolving the exact one-graviton doublet at every nonzero momentum

The interaction and scattering question requires an identification that
also works for nonlinear readouts. Write $\mu=L^{-2}$ for the oscillator
mass, $d(p)=\|e^{ip}-1\|_2$ for the chord in the three-dimensional
momentum torus, and $\omega(p)=\sqrt{\mu^2+d(p)^2}$. At **every nonzero
translation momentum** $k$ the true microscopic Hamiltonian has precisely
two states, counted with multiplicity, within $L^{-3}/1152$ of
$E_H+\omega(k)$ for all sufficiently large $L$. Both have odd occupation
parity. These are complex translation sectors; adjoining the conjugate
sector for a real standing wave changes the count when $-k\ne k$.

Here is the threshold estimate that makes the assertion uniform. For
$0<\mu\le1/2$ in spatial dimension $D$, the dispersion satisfies
$$
 \omega(p)+\omega(q)-\omega(p+q)\ \ge\ \mu^{3/2}/(128D).
$$
Set $x=\omega(p)\le y=\omega(q)$ by exchanging the labels if necessary.
The two real Euclidean unit vectors (the complex slots represent real pairs)
$$
 U=((1-e^{-ip})/x,\mu/x),\qquad V=((e^{iq}-1)/y,\mu/y)
$$
give the exact identity
$$
 (x+y)^2-\omega(p+q)^2=3\mu^2+xy\|U-V\|^2.
$$
Indeed the spatial part of $xU+yV$ has norm $d(p+q)$. The sum of the
real parts of the spatial entries of $U-V$ is
$[d(p)^2/x+d(q)^2/y]/2$. Divide the identity by
$x+y+\omega(p+q)\le4y$. If $y\le\sqrt\mu$, the mass term alone suffices.
Otherwise $d(q)^2/y=y-\mu^2/y\ge y/2$, so the squared spatial norm is
at least $y^2/(16D)$ by Cauchy–Schwarz. The excess is at least
$xy^2/(64D)$. For $x\ge\sqrt\mu/2$ this already proves the claim.
Otherwise $x<y/2$ and the last slot gives at least
$\mu^2/(16x)>\mu^{3/2}/8$ in the excess.
The power is optimal for this box regulator:
at $p=q=(2\pi/L,0,0)$, $L^3$ times the excess tends to
$(3+(2\pi)^4)/(8\pi)$.

Successive merging of momenta costs at least this bound per merge,
including for homogeneous quanta. At $k\ne0$ the reference has exactly
two one-quantum states and every multiparticle energy is above them by
at least $L^{-3}/384$. Apply the min-max proof in §2 in each momentum
**and parity** sector. The number cutoffs, physical projection, similarity,
fast inverse and polar isometry there all preserve both symmetries.
The squeezed reference vacuum is even, each created quantum reverses
parity, and the true simple vacuum is even by its nonzero overlap with
the even vacuum quasimode. The $O(L^{-5})$ eigenvalue and ground-energy
errors are uniform in these restrictions. This proves the rank and parity
claim. The distance in operator norm between the exact band projector and
the projector onto the two embedded normalized trial states is $O(L^{-2})$
by their residuals in §3, the outer gap, and equality of ranks. The result
leaves possible $O(L^{-5})$ splitting inside a doublet.

The wider $L^{-2}/3$ window of §4 has a different exact count. Fix
$k=2\pi d n_0/L$ with primitive $n_0\in\mathbb Z^3$ and $d\ge1$ fixed.
Its limiting rank is the number of partitions of $d$ into
positive integers of two polarization colors, counting bosons at a given
momentum symmetrically. For example $d=1,2,3$ have ranks $2,5,10$.
To see this, an energy $O(L^{-1})$ bounds the number of nonzero quanta
and their mode indices independently of $L$. Even one zero quantum adds
$L^{-2}$ above the one-particle energy bound. Among the finitely many
remaining nonzero configurations, a noncollinear or oppositely directed
partition costs order $L^{-1}$ by the strict continuum triangle inequality.
Each positively collinear partition costs only $O_{d,n_0}(L^{-3})$.
These facts give the count for all large $L$ and an outer gap of order
at least $L^{-2}$. Sectorwise min-max transfers it to the actual spins.
The quasimodes for the finitely many partitions have residual $O(L^{-5})$
by the [packet estimate](TENSOR_WAVE_INTERACTIONS.md#packet-evolution-in-the-free-spin-family).
Their spanned projector is within $O_{d,n_0}(L^{-3})$ of the true wider
projector. In particular a particle count inferred just from the width used
in the original spectral-weight test would overcount at $d=2$.

### How much of the wider line an even metric probe sees

For a worked example put $p=(0,2\pi/L,0)$, $k=2p$ and take the normalized
$xz$ component, which is TT at both momenta. Use the actual bounded local
cosine with fixed real $\lambda$ and the Fourier normalization
$$
 O_L(k)=\sqrt{2\omega(k)/V}\sum_x e^{ikx}\cos(\lambda Q_{R,x,xz}).
$$
Choose the sign of the translation character to match the outgoing state.
The narrower doublet has exactly zero weight by parity. The wider window
also contains three even states. If $\sigma_L^2$ is the onsite $xz$
variance in the full reference vacuum, including the frozen normal modes,
their total spin weight satisfies
$$
 \|\Pi_{\rm wide} O_L(k)\Omega_H\|^2
 =e^{-\lambda^2\sigma_L^2}\frac{\lambda^4\omega(k)}
                                   {4V\omega(p)^2}+O_\lambda(L^{-3}).
$$
In the reference vacuum the only visible pair is two $xz$ quanta at $p$.
The local creation coefficient is $e^{\pm ipx}/\sqrt{2V\omega(p)}$.
The Weyl formula gives the normalized two-particle cosine matrix element
as minus $\lambda^2/\sqrt2$ times its square times
$e^{-\lambda^2\sigma_L^2/2}$. The Fourier sum gives the displayed result.
The variance converges to a finite Brillouin-zone integral: the nonzero
mode singularity is bounded by $C/|p|$ near zero and the single homogeneous
term is $O(L^{-1})$. Thus $L^2$ times the spin weight tends to
$e^{-\lambda^2\sigma_\infty^2}\lambda^4/(4\pi)$.

For the transfer, $\|O_L\|\le\sqrt{2V\omega(k)}=O(L)$, so the true
ground-state and wider-projector errors cost $O(L^{-2})$ in amplitude.
On the reference vacuum a single onsite spin Weyl exponential differs
from the canonical exponential by $O_\lambda(L^{10}/R)$. Apply the
single-site version of the quadrature bound in §4 under the Duhamel
integral. Onsite canonical displacement shifts onsite annihilators by
bounded constants, preserving the $C_\lambda(VL^2)^2$ second-number
moment bound there. The bounded Fourier sum costs $O(L)$ once more.
The embedded trial modes have $O_{d,n_0}(L^{-12})$ norm error before
spectral projection. The resulting $O(L^{-2})$ amplitude error changes
an $O(L^{-1})$ projected amplitude squared by $O(L^{-3})$.
[Thresholds and independent oscillator matrix elements](scripts/tensor_kernel_and_shell.py)

## The linear metric coordinate and its response to a force

For the same free spin Hamiltonian, let $f$ be one of the real unit standing
waves in section 4, let $\omega=\omega_L(m)$, and use the *linear* coordinate
$A_R=\sqrt{2\omega}\,Q_R(f)$. In the common occupation representation,

$$
 \|A_R\Omega_H-v_f\|=O_m(L^{-1}),\qquad
 \|(1-\Pi_L)A_R\Omega_H\|^2=O_m(L^{-2}).
$$

In particular the spectral weight in the specified window tends to one for
each polarization. Orthogonal polarizations have limiting cross weight zero.
The estimates apply to any fixed nonzero mode index as the box grows.

The step that permits the unbounded limiting coordinate is an energy
estimate on the error vector itself. The site and bond squares in $F_R$ give
$H\ge\omega^2 Q_R(f)^2/2$ as quadratic forms. This follows by orthogonally
diagonalizing the real spatial stiffness matrix inside the sum of operator
squares. Write $\delta=v_0-\Omega_H$ in the phase convention of section 4.
The ground energy is $O(L^3)$, $\|\delta\|=O(L^{-3})$, and
$\|(H-E_H)v_0\|=O(L^{-5})$. Hence

$$
 \langle\delta,H\delta\rangle
 =E_H\|\delta\|^2+\langle\delta,(H-E_H)v_0\rangle=O(L^{-3}),\qquad
 \|A_R\delta\|^2\le 4\langle\delta,H\delta\rangle/\omega=O_m(L^{-2}).
$$

On $N\le2M+2$ the norm of $A_R$ is at most
$C\sqrt{\omega V(M+1)}=O_m(L^5)$. Section 3 bounds the difference
between $v_0$ and the cut reference vacuum by $O(L^{-12})$ there.
On the remaining reference tail the sixth number moment bounds
$\|(N+1)^{1/2}{\bf1}_{N\ge M}|0\rangle\|=O(L^{-14})$.
The spin-to-oscillator quadrature estimate of section 4 on the reference
vacuum costs $O(\sqrt{\omega V}\,L^{10}/R)$. The canonical normalized
quadrature sends $|0\rangle$ exactly to $|1_f\rangle$. Section 3 transfers
this vector to $v_f$, proving the assertions.

Let $\mu_Q$ be the positive transition measure of $Q_R(f)$ from the actual
ground state, with $E$ measured above it. For imaginary frequency $i\nu$
write $\chi_Q(i\nu)=2\int E(E^2+\nu^2)^{-1}d\mu_Q(E)$. Then

$$
 \lim_{L\to\infty}\omega^2\chi_Q(i\omega z)=\frac1{1+z^2},
 \qquad z\ge0 .
$$

Indeed $2\omega\,d\mu_Q$ has weight $1+O_m(L^{-1})$ on
$|E-\omega|\le L^{-2}/3$ and $O_m(L^{-2})$ outside. For $z>0$ the
rescaled integrand $x/(x^2+z^2)$ is bounded. At $z=0$ use the true gap
$E\ge L^{-2}+O(L^{-5})$ on the complement and $\omega=O_m(L^{-1})$.
Parity eliminates the vacuum matrix element. The off-window contribution
is then $O_m(L^{-1})$ even in the static susceptibility.

There is a curvature normalization as well. For momentum along a lattice
axis take the linear metric readout $h=Q_R$ and the unit transverse
traceless polarization $f$. With $\ell=4\sin^2(\pi |m|/L)$ use the nearest
neighbor spatial Laplacian and the Hamiltonian time derivative. The electric
Weyl component $C_{0i0j}f^{ij}$ has transition multiplier $(E^2+\ell)/4$
on $Q_R(f)$. This follows from $R_{0i0j}^{\rm TT}=E^2h_{ij}^{\rm TT}/2$
and $R_{ij}^{\rm TT}=(\ell-E^2)h_{ij}^{\rm TT}/2$. The band-limited
tidal strength in this readout therefore satisfies

$$
 L^3\|\Pi_L C_f\Omega_H\|^2 \longrightarrow (2\pi |m|)^3/8 .
$$

The normalization is per unit standing wave in the model's clock and
strain units. The proof uses a finite frequency band, so it requires
no bound on time derivatives of high-energy errors.

### Stationary energy and directed flux from local spin letters

There is a distinction between the collective lowering letter $B$ and
the annihilator $a$ of a propagating wave. In the canonical chart put
$K=r-\Delta$, $K(k)=\omega_k^2$, $U=g=1$. In a real polarization
basis matched at opposite momenta,
$$
 B_k=u_k a_k+v_k a_{-k}^\dagger,\qquad
 u_k=(\omega_k^{-1/2}+\omega_k^{1/2})/2,\quad
 v_k=(\omega_k^{-1/2}-\omega_k^{1/2})/2 .
$$
Thus even a product of two commuting *spin* lowering letters can have
a stationary number matrix element. This invalidates the argument
that a holomorphic source must have only twice the wave frequency.

Here is an exact elastic source calculation. For each flavor, form the
local canonical energy density and a Hermitian quadratic source
$$
 \begin{aligned}
 T_x&=\tfrac12\big[P_x^2+rQ_x^2+\sum_i(\nabla_iQ_x)^2\big],\\
 H_x^{\rm pair}
 &=\tfrac12\big[r B_x^2+\sum_i(\nabla_i B_x)^2+B_x(KB)_x\big]
       +\text{adjoint}.
 \end{aligned}
$$
Sum over flavors. Differences are forward and $K$ uses both neighbors.
For one-quantum input $p$ and output $q$ use the transferring Fourier
component and subtract the vacuum term. Put
$M(p,q)=r+\sum_i(e^{ip_i}-1)(e^{-iq_i}-1)$. Omitting the identical
external polarization inner product, the energy form factor is
$(\omega_p\omega_q+M)/(2\sqrt{\omega_p\omega_q})$. For the pair source
the corresponding expression is
$$
 \left(\frac{1}{\sqrt{\omega_p\omega_q}}-\sqrt{\omega_p\omega_q}\right)
 \frac{M+(K(p)+K(q))/2}{2}.
$$
Indeed the gradient contraction gives $M$ and placing $K$ on one
commuting letter gives the symmetrized leg eigenvalue. The number
coefficient of the two conjugate orderings is $2(u_pv_q+v_pu_q)$.
For **every equal-energy transfer** $\omega_p=\omega_q=\omega$ the
pair-source form factor is therefore exactly $(1-\omega^2)$ times the
energy form factor, including its complex phase and polarization.
At equal energy the holomorphic half and the adjoint half contribute
equally since $u_pv_q=v_pu_q$; doubling just the holomorphic half
therefore gives this same elastic matrix element in an annihilation row.
Vacuum subtraction extends this identity to individual elastic
one-body terms on Fock space. Multiplying one letter in every
polarized bilinear symmetrically by $1+K+\cdots+K^{m-1}$ gives
$1-\omega^{2m}$ in place of $1-\omega^2$, with a finite stencil for
each $m$. On any fixed $\omega\le\omega_*<1$ the multiplicative error
is at most $\omega_*^{2m}$. At $\omega=1$ the letters are unsqueezed
and an equal-time holomorphic quadratic has zero vacuum-subtracted
number matrix element within that frequency space.

Directed flux requires further information. Any translation-invariant
quadratic in commuting lowering letters has a forward diagonal number
form factor even under $p\mapsto-p$ for the same real polarization.
The two contractions into $B_pB_{-p}$ symmetrize the Fourier kernel at
$p,-p$. The energy flux of oppositely traveling waves has opposite
sign. An oriented mixed bilinear on neighboring sites supplies it,
$$
 J_i=\frac{i}{2}\sum_{x,\alpha}
       ( B_{x+\hat i,\alpha}^\dagger B_{x,\alpha}
          -B_{x,\alpha}^\dagger B_{x+\hat i,\alpha}).
$$
Its canonical restriction is exactly $\sum_{p,h}\sin p_i\,a_{p,h}^\dagger
a_{p,h}$ on physical modes. The momentum symbol is $\sin p_i$; the
anomalous terms cancel between $p$ and $-p$ and $u_p^2-v_p^2=1$.
The frozen normal number terms vanish on the normal vacuum. This is
the group-velocity flux $\omega_p\partial_{p_i}\omega_p=\sin p_i$ in
the model units. Direct substitution of the spin letters also gives
$J_i=-\sum_{x,\alpha}\{P_{x,\alpha}+P_{x+\hat i,\alpha},
Q_{x+\hat i,\alpha}-Q_{x,\alpha}\}/4$ exactly after telescoping.

The link readout also works at **nonzero elastic transfer**. For the
canonical wave energy with each bond split equally between its endpoints,
the continuity-equation current on $xy$ is
$j^E_{xy}=-\{P_x+P_y,Q_y-Q_x\}/4$. This follows by differentiating
the site energy with $\dot Q=P$, $\dot P=-KQ$ and collecting the two
ends of each bond. Relative to the oriented $B^\dagger B$ link above,
the difference is $(\{P_x,Q_x\}-\{P_y,Q_y\})/4$, a time derivative of
$(Q_x^2-Q_y^2)/4$. Hence the two currents have identical elastic
matrix elements. The same energy-density convention is obtained in the
pair formula by averaging the forward and backward gradient-square terms
at $x$, on both sides. The form-factor proof works for each gradient
separately. Equivalently, in the link-centered Fourier convention the
oriented readout has the form factor
$$
 (u_pu_q-v_pv_q)\sin[(p_i+q_i)/2]
$$
times the external polarization overlap. On an elastic pair the first
factor is one and the discrete divergence vanishes by
$\sum_i2\sin[(p_i-q_i)/2]\sin[(p_i+q_i)/2]=(K(p)-K(q))/2=0$.
Thus the scalar and directed sources can both be matched throughout a
low-frequency elastic band in the reference wave theory.

**Measurement in the true spin band.** Take fixed primitive index
$n_0\ne0$, $k=2\pi n_0/L$, with the original $R=L^{32}$ family.
Use the two local formulas with $B_R$, and let $\psi$ be any normalized
energy eigenvector in the microscopic doublet. Subtract the vacuum
expectation for each reading and write the difference as $\Delta_\psi$.
Then for the actual stationary states
$$
 \begin{aligned}
 \Delta_\psi\Big\langle\sum_x H^{\rm pair}_{R,x}\Big\rangle
    &=\omega_k(1-\omega_k^2)+O_{n_0}(L^{-3/2}),\\
 \Delta_\psi\langle J_{R,i}\rangle
    &=\sin k_i+O_{n_0}(L^{-3}).
 \end{aligned}
$$
In particular the errors are smaller than the box-scale wave energy.
For the proof take the matching normalized one-particle quasimode $v$
and its underlying canonical $u$. Do the same for the even vacuum.
The primitive-band outer gap is of order at least $L^{-2}$, giving
$\|\delta\|=O(L^{-3})$ for $\delta=\psi-v$. Both energies are
$E_{\rm ref}+O(L^{-5})$ about their common reference eigenvalue
$E_{\rm ref}=O(V)$, with the quasimode error understood in residual
norm. Thus $\langle\delta,H\delta\rangle=O(L^{-3})$.

Both microscopic readings are form-bounded in absolute value by $C H$.
For flux use the anticommutator and Cauchy–Schwarz. For the total
pair source periodic summation by parts gives the difference of the
$K$-weighted $Q$ and $P$ squares. The positive $K$-weighted $Q$
squares already occur in $H$, and $K\le r+12$ bounds the $P$ squares
by the onsite kinetic term. Their reference counterparts and spin
operators have full-output norm $O(V(M+1))$ on the number window and
differ by $O(V(M+1)^2/R)$ there by the two-letter estimate in §2.
Taking more than six number moments in §3 makes the cutoff tail
negligible even after the extra number factor. The remaining
$O(M^2/R)$ isometry difference times $O(V(M+1))$ costs $O(L^{-5})$.
Consequently applying either reading to $v$ agrees in norm to
$O(L^{-5})$ with applying the corresponding canonical reading to $u$.

The reference flux has $u$ as an exact eigenvector, including for
arbitrary superpositions of the two polarizations at a fixed $k$.
For the pair energy subtract its reference vacuum scalar $c_L=O(V)$.
The centered operator applied to the vacuum or to one quantum has norm
$O(\sqrt V)$. In a mode basis each pair-creation coefficient is bounded
by a constant times $\omega+\omega^3$ on physical modes or by $K(k)$
on normal modes; distinct created pairs are orthogonal up to their
interchange, and there are $O(V)$ of them. The fixed incident
occupation adds only a bounded Bose factor. Hence the cross term with
$\delta$ is $O(L^{-3}\sqrt V)$ for the pair energy and $O(L^{-3})$
for the bounded flux eigenvalue. The quadratic error is $O(L^{-3})$
by the form bounds, also after allowing $|c_L|\|\delta\|^2$. This
transfers the forward number coefficients to the true stationary states.

**Between distinct microscopic momenta.** Fix two different nonzero
primitive indices and denote their momenta by $p,q$. Write $w_x=e^{i(q-p)x}$,
using $w_{x+\hat i/2}$ on an oriented link. For either of the two weighted
readings $O_R(q-p)$ the true doublets obey
$$
 \langle\psi_q,O_R(q-p)\psi_p\rangle
   =\langle u_q,O_{\rm can}(q-p)u_p\rangle+O_{pL,qL}(L^{-3/2}).
$$
Here each $u$ has the polarization matched by the corresponding band
projector. The estimate is for the first, nearest-neighbor pair density
and the oriented bilinear. For reference energies $\omega_q=\omega_p$
it transfers the elastic form factors above with error smaller than
their natural order $L^{-1}$. The actual energy transfer differs from
zero by at most $O(L^{-5})$ in this case; a lattice symmetry relating
the two states gives exact equality of their energies.

Two estimates justify the transfer. First $O_{\rm can}(q-p)$ and its
adjoint applied to the relevant one-particle states have norm $O(\sqrt V)$.
For any bounded-stencil bare quadratic the squared pair coefficients are
bounded by $C/(\omega_l\omega_{q-p-l})$. Away from the two indices with
a zero leg, summing the arithmetic-mean bound uses
$\sum_{l\ne0}1/\omega_l^2=O(V)$ in three dimensions. Each zero-leg
term also costs at most $O(L^3)$ because the other index is nonzero.
The remaining one-particle output and the stimulated pair factor obey
the same bound. No vacuum scalar occurs at this nonzero transfer.
The two-letter cutoff comparison again costs $O(L^{-5})$ on the trial
vectors. Second the matrix element between the two error vectors is
$O(L^{-2})$. To see this, split the weighted site-$K$ term by discrete
summation by parts. A difference hitting a weight costs $O(L^{-1})$
and leaves at most one undifferentiated $Q$, whose site-summed norm is
bounded by $C r^{-1/2}\langle H\rangle^{1/2}$. Here $\langle H\rangle$
is the unnormalized energy form of the input. The other factors are
$K$-controlled gradients or momenta. For the weighted link current use
its energy-current form and move the onsite anticommutator difference
onto the weight. Cauchy–Schwarz gives for both bilinear forms a bound
$C(1+L)\langle H\rangle_{\delta_q}^{1/2}
\langle H\rangle_{\delta_p}^{1/2}=O(L^{-2})$. The cross terms are
$O(L^{-3}\sqrt V)$ by the first estimate. This establishes an
off-diagonal spin measurement without an assumption about scattering.

A separate full-matrix check on the 343-state three-site thin ring,
$R=1,\ U=1,\ r=0.4,\ g=0.08$, resolves opposite translation sectors
with a TT source. Its ground level is an odd doublet; the check fixes
a real ground polarization by projection. The two conjugate stationary
excitations give identical subtracted pair readings $0.049643948$
and opposite oriented bilinears $\pm0.866025404$. With these diagnostic
couplings the energy flux carries the additional factor $g$. This
small ring checks direction and parity separately from the asymptotic
normalizations. [Wave-source and full-ring checks](scripts/tensor_kernel_and_shell.py)
· [Scalar threshold and elastic-source identities in Lean](UnifiedTheory/Audit/KFTensorSpinWaveSource.lean)

The calculations establish an energy and flux carried by the waves
already present. A gravitational constraint requires a coupling to these
operators, including the nonzero-transfer response with the required
inverse Laplacian. Multiplying a bounded local lift by $C$ still gives
the zero Newtonian pole of the [constraint calculation](TENSOR_WAVE_INTERACTIONS.md#a-quadratic-source-inside-the-spin-constraint).

## An interacting shear with an exact static susceptibility

**A microscopic matter response.** Take one square in the $xy$ plane
with SU(2) gauge invariance at its vertices. Use the orthonormal loop
characters $j=0,1/2,1$ as a finite matter space. In units chosen for this
example the electric operator is $D_{jj}=j(j+1)$ and the magnetic operator
is $M=I-\chi_{1/2}/2$ compressed to those characters. Its two adjacent
off-diagonals are $-1/2$. Both operators are positive semidefinite.
For the local spatial metric $\mathrm{diag}(e^u,1,e^{-u})$, give the
two $x$ electric edges weight $e^u$, the two $y$ edges weight one,
and the magnetic $xy$ face inverse area-squared weight $e^{-u}$. Thus

$$
 W(u)=\tfrac{1+e^u}{2}D+e^{-u}M,\qquad
 \tau=-W'(0)=M-D/2 .
$$

This is an oriented Hamiltonian probe. The curvature-source test for the
four-dimensional Wilson continuum uses a different, translation-normalized
stress operator. [Hamiltonian Wilson lattice gauge theory](https://doi.org/10.1103/PhysRevD.11.395)

At one spin site put $q=(Q_{xx}-Q_{zz})/\sqrt2$ and replace $u$ by
$gq$ using the spectral calculus. The joint Hamiltonian
$H_{\rm spin}+W(gq)$ is positive at every real $g$. Its ground state
depends on the coupling. Measure $q$ and the fixed flat-reference
operator $\tau$ independently. If $\Delta_n$ and $d_a$ denote the
positive spin and matter excitation energies at $g=0$, ordinary
ground-state perturbation theory gives the exact first derivative

$$
 \left.\partial_g\langle q\tau\rangle_c\right|_0
 =2\sum_{n,a>0}
   \frac{|\langle n|q|0\rangle|^2|\langle a|\tau|0\rangle|^2}
        {\Delta_n+d_a}.
$$

Terms in which only one subsystem is excited cancel on centering.
On the full 784-state spin carrier times three matter states, the sum
is $0.2024252812$. Diagonalizing the *coupled* 2,352-state Hamiltonian at
$g=\pm0.001,\pm0.002$ and extrapolating the centered mixed readings gives
$0.2024252813$. The same spin carrier gives static shear susceptibility
$0.36638316$ from its spectral sum. Directly varying the applied force
in its ground energy gives $0.36638466$. In the uncoupled spin parent the
linear spatial curvature and staggered spin energy have opposite parity.
Their positive-time autocorrelations at time $0.025$ are $0.112044815$
and $0.013089034$ in the stated smears, while the mixed entry vanishes
by symmetry. These are separate tests of a force on shear and a source
for curvature. [Spin and joint plaquette calculations](scripts/tensor_wave_volume_limit.py)

With one independent plaquette at each site, differentiating the
connected time-ordered cross correlation at $g=0$ inserts
$\int du\,\sum_x q_x(u)\tau_x(u)$. Factorization of the product vacuum
and independence of the plaquettes give the time convolution of the spin
shear correlation with the single-plaquette stress correlation. For a
unit spatial mode of this polarization its Fourier transform is exactly
$\chi_Q(i\nu)\chi_\tau(i\nu)$. The three-level plaquette has
$\chi_\tau(0)>0$. After division by the independently measurable
$\chi_\tau$, the joint first derivative has the normalized pole derived
above. This statement takes the derivative at zero coupling before the
volume limit. At the next order an ordinary plaquette gives static
stiffness. For flat eigenstates of $W(0)$ the ground energy has

$$
 E_W''(0)=\langle M+D/2\rangle-2\sum_{a>0}|\tau_{a0}|^2/d_a
          \simeq 0.0924980383 .
$$

Pairing opposite orientations removes the linear force and doubles
this quadratic coefficient.

**A local modification and a finite-coupling theorem.** Write $W_0=W(0)$.
Choose a real antisymmetric matrix $A$ in its eigenbasis by
$A_{a0}=\tau_{a0}/d_a$, $A_{0a}=-A_{a0}$, with all other entries zero.
Define $W_{\rm rot}(u)=e^{uA}W_0e^{-uA}$. This is a change to the matter
Hamiltonian. Its positivity and its ground-to-excited strain matrix
elements follow exactly from unitary conjugation and
$[A,W_0]_{a0}=-\tau_{a0}$. It consequently preserves the connected
first derivative just measured. All its clamped energy levels are
independent of $u$. Its quadratic Euclidean response to a background
strain at frequency $\nu$ is

$$
 \langle W_{\rm rot}''(0)\rangle
  -2\sum_{a>0}\frac{d_a|\tau_{a0}|^2}{d_a^2+\nu^2}
 =2\nu^2\sum_{a>0}\frac{|\tau_{a0}|^2}{d_a(d_a^2+\nu^2)} .
$$

Here the first term equals $2\sum|\tau_{a0}|^2/d_a$ by the double
commutator. The susceptibility vanishes at zero frequency and is
strictly positive at every nonzero frequency for this plaquette.
Unitary dressing of a finite matter Hamiltonian also occurs in gauge
models of cavity QED. [Related unitary light–matter couplings](https://doi.org/10.1038/s41567-019-0534-4)

On the periodic spin lattice take a copy of this modified plaquette at
every site. Fix a unit axial transverse traceless standing wave $f$ of the
coupled polarization, choose $q_x$ as its local polarization coordinate,
and apply a real force $J$ to $Q_R(f)=\sum_x f_x q_x$. Take the large-spin
limit at each fixed $L$ before the infrared limit. For *every* fixed
coupling $g$ and load $J$, the limiting ground energy satisfies

$$
 E_L(g,J)-E_L(g,0)=-\frac{J^2}{2\omega_L^2}.
$$

In fact every eigenvalue of the limiting canonical Hamiltonian shifts by
this same amount. Translate the canonical $Q$ coordinates by
$a f$, $a=J/\omega_L^2$, and rotate the matter space at site $x$ by the
compensating matrix $e^{-gaf_x A_x}$. The translation acts entirely in
the physical Fock space since $Cf=0$. The rotations commute with its
projection $P$. Their product cancels the change in every $W_{\rm rot}$,
including after compression of the local matter operator to the physical
space. The oscillator potential minus the load changes by the displayed
constant upon completing its square; the momenta are unchanged. This is
an operator equivalence for finite displacements.

For the passage from finite spins at fixed $L$, embed the symmetric
occupation chart in the finite-mode Fock space. The onsite bound of
section 1 and the shear square bound give a uniform number expectation
on bounded-energy states, since the linear load is bounded in form by
half the spin energy plus a constant. Uniformly bounded number gives
norm-compactness of these vectors at fixed volume. Also
$\|CB_R\psi_R\|=O(R^{-1})$ on such a sequence; testing against finite
occupation vectors puts its strong limit in $\mathrm{ran}\,P$. The
positive slow squares are lower semicontinuous by weak convergence of
their factors. The linear load converges by the same weak convergence
and strong convergence of the states. Each $W_{\rm rot}(gq_x)$ is bounded
uniformly in $R$. Its matrix entries are finite sums of exponentials of
$q_x$. These converge strongly because the quadratures converge on the
finite-particle core of their self-adjoint oscillator limit. Conversely,
physical finite-particle vectors form a form core at fixed $r>0$ and lift
by $I_R$ to exact zero-penalty vectors with convergent energy, including
the bounded matter term. The min–max principle gives the ordered
low eigenvalue limits with multiplicities. This argument also handles
the finite tensor product of local matter spaces. It supplies an ordered
limit for the active symmetric spin sector. The free theorem above
separately supplies the explicit simultaneous scaling $R=L^{32}$.

**An excitation bound at every coupling.** In the limiting finite box let
$d\mu_Q(E)$ again measure the shear transitions from a normalized ground
state. The exact load law and the canonical momentum sum rule give

$$
 2\int_{E>0}\frac{d\mu_Q(E)}{E}=\omega_L^{-2},\qquad
 2\int_{E>0} E\,d\mu_Q(E)=1 .
$$

For the first identity use second-order perturbation in $J$. Compact
resolvent gives an isolated ground eigenspace at fixed volume. Even for a
degenerate ground space the exact spectrum shift makes the first-order
effective matrix zero and the second-order matrix a scalar on that space.
For the second identity $[Q(f),[H,Q(f)]]=1$ in canonical units. The
projected matter terms commute with $Q(f)$ because it preserves the
constraint subspace and commutes with all coordinate functions there
before compression. Equivalently a boost by $e^{itQ(f)}$ shifts just
the conjugate kinetic energy. The probability measure
$2\omega_L^2\,d\mu_Q/E$ has mean squared energy $\omega_L^2$. Therefore
for every $b>1$ at least $1-b^{-2}$ of the static susceptibility is
carried at $0<E\le b\omega_L$. With $b=2$ this is three quarters
uniformly in $g$ and $L$. Since $\omega_L(m)\to0$ at fixed nonzero $m$,
a positive uniform energy gap for this observable is impossible. A
single sharp propagating excitation at fixed nonzero coupling requires
more information about the frequency distribution.

The symmetry also explains its physical limit. In the modified model
the instantaneous matter shear force is a commutator
$-\partial_u W_{\rm rot}(u)=-[A,W_{\rm rot}(u)]$. Its diagonal in
every clamped energy eigenspace vanishes. The freely varied parameter
$g$ remains in the construction. A derivation of gravity would have
to obtain the coupling to total energy and the nonlinear constraint
equations from the same dynamics. The finite model establishes the
static response of its transverse shear in the presence of matter.

### A soft shear distinguishes two mechanisms

The displacement argument works for a superposition of physical static
loads. Write $K=r-\Delta_{\rm lat}$ on $\ker C$ and $j$ for their sum.
Translate by $K^{-1}j$ and use the corresponding rotation at every
plaquette. The exact energy shift is $-\langle j,K^{-1}j\rangle/2$.
The static effective energy, obtained by Legendre transformation in
these loads, is therefore exactly quadratic in their mean shear. Its
third derivative vanishes, including for one uniform traceless shear
and two hard modes. This conclusion holds for every choice of the
local anti-Hermitian generators, including choices that break occupation
parity. The direct linear identification of the spin coordinate with
the metric thus fails the nonzero static Einstein cubic in the
project's TT profile. [Normalized Einstein cubic](SPIN_BLOCK_WAVE_PARENT.md#8-the-remaining-einstein-mismatch-is-explicit)

One can test exactly which dependence is missing. Impose a flat uniform
*background* metric $\operatorname{diag}(e^{2t},e^{-2t},1)$ and measure
the hard polarization in an orthonormal frame, at fixed coordinate wave
number. Keep the canonical kinetic term and contract the three bond
squares with the inverse background metric. Then, with
$\ell_i=4\sin^2(k_i/2)$,

$$
 K_t(k)=r+e^{-2t}\ell_x+e^{2t}\ell_y+\ell_z,\qquad
 \left.\partial_t\big[\chi_{Q,t}(0)^{-1}\big]\right|_{t=0}
       =2(\ell_y-\ell_x).
$$

The second equality is exact at every matter coupling in the ordered
spin limit. Apply the same displacement proof with $K_t$ in place
of $K$. On an axial hard mode the transverse strain may be taken as
an off-diagonal polarization orthogonal to the propagation direction.
The calculation also works if independent copies of the matter cells
couple to each polarization. The regulator $r$ is independent of $t$.
The derivative vanishes at zero hard momentum and has the metric
value $2(k_y^2-k_x^2)$ to leading order in coordinate momenta.
Geometrically, the proper wavelength changes under the shear.

For an $x$-directed wave the inverse susceptibility changes by
$-2\ell_x$ per unit external shear and by zero per unit uniform
*dynamical* shear in the linear metric readout above. The difference
survives after division by $\ell_x$ in the continuum. Reproducing
the same response to both preparations is a necessary background
independence test in these matched frames. A common rescaling of a
nonzero metric normalization cannot turn the zero into $-2\ell_x$.

### The soft insertion can be a quantum spin coordinate

The six-channel parent permits a direct test without treating $t$ as an
external coefficient. In the oscillator chart set
$t_x=(Q_{xx,x}-Q_{yy,x})/4$ and take $q_x$ to be the orthonormal $yz$
shear. Couple the plaquette rotations to $q_x$; their local matrix
elements can be those of the three-level example above. On an $i$ bond
write $t_e=(t_x+t_{x+\hat i})/2$, $d_iq=q_{x+\hat i}-q_x$ and
$(\sigma_x,\sigma_y,\sigma_z)=(-1,1,0)$. For each $x$ or $y$ bond replace
its hard shear square by

$$
 \frac12\big\|(1+\sigma_i\lambda t_e)d_iq\big\|^2+
 \frac12\big\|\lambda t_e\,d_iq\big\|^2 .
$$

Here $\|B\|^2$ in the Hamiltonian means $B^\dagger B$. Leave the $z$ bond
as supplied. This is a positive local operator even before the spin
limit, where different onsite quadratures can fail to commute. In the
canonical chart the bond weight is at least $1/2$ for every real strain.
Its derivative at $\lambda=0$ is the insertion
$V_3=\sum_{x,i}\sigma_i t_e(d_iq)^2$. The fluctuating strain in this
operator has its own conjugate momentum.

Apply a hard load $JQ(f)$ to an $x$-directed standing wave and a soft
load $\langle Kd,Q\rangle b$ where $d=\mathrm{diag}(2,-2,0)$ is uniform.
Both enter the Hamiltonian with a minus sign. In the unperturbed
coupled ensemble these loads translate $t_x$ by $b$ and $q_x$ by
$J f_x/K(k)$. The rotations compensating the plaquettes commute
with $V_3$. Write $F_\lambda(b,J)$ for the free energy of the canonical
finite box and take its first derivative in $\lambda$ at zero.
The thermal variational formula makes this derivative $\langle V_3\rangle$.
At fixed volume the oscillator is confining. Compression of a scalar
coordinate potential averages it in the normal Gaussian, and the
compressed matter potential is a bounded matrix. The bond weights have
a common positive lower bound. In the heat trace one can differentiate
at zero by the Duhamel formula, or by domination on oscillator Brownian
bridges by the confining quadratic weight times a polynomial of degree
four. This justifies the first insertion at every finite inverse temperature.

Taking one soft and two hard load derivatives gives

$$
 K(k)^2\,
 \partial_b\partial_J^2
       \left.\partial_\lambda F_\lambda(b,J)\right|_{\lambda=0}
 =2\sum_{x,i}\sigma_i(d_i f)^2
 =2(\ell_y-\ell_x).
$$

Indeed the term linear in $b$ and quadratic in $J$ is already a
multiple of the identity. Third finite differences give the same
answer at finite loads. It is independent of the matter coupling,
the matter state contractions and the inverse temperature, so its
zero-temperature limit exists in this order. This agrees with the
independently imposed flat metric response. The hard-propagator
factors are removed by $K(k)^2$ and $b$ is calibrated by the soft
displacement. The positive square implements the desired metric
derivative as a microscopic choice. The calculation tests whether that
choice survives as an observable when its soft leg is quantized.

An independent energy calculation retains both dynamical oscillators
and the three-level rotated plaquette. With $K=1.2$, $\ell_x=0.8$,
soft frequency $0.9$ and $g=0.7$, the ground energies at both soft
loads, three hard loads and two nonzero values of $\lambda$ give
$-1.60000000$ after extrapolation. These are eigenvalues of a 648-state
Hamiltonian. The analytic value is $-2\ell_x=-1.6$.
[Independent energy differences](scripts/tensor_wave_volume_limit.py) ·
[Exact finite-difference arithmetic](UnifiedTheory/Audit/KFTensorYMResponse.lean)

**Transfer of an entire supplied static cubic.** The argument does not
require a soft momentum. For a homogeneous coordinate cubic $V$ built
from strains and spatial differences, an insertion in the ensemble
with a physical load $j$ is exactly $\langle V(Q+K^{-1}j)\rangle_{g,0}$.
Here $g,0$ means the interacting ensemble at zero load, at the same
temperature. For three load increments $Ka,Kb,Kc$ the alternating
eight-term sum of these expectations is $D^3V[a,b,c]$. This follows
by expanding a trilinear form. All terms containing a fluctuating
coordinate cancel identically, including contractions in the normal
vacuum. This holds for any three real physical profiles. It is an
identity of first-order insertions and thereby also applies directly
to the coordinate part of the previously checked Einstein curvature
square, with the matching lattice stencil or in its smooth-profile
limit. Along the normalized continuum TT profile whose term is
$c_3 a^3$, the third derivative is $6c_3$ in that normalization.
Its value as a microscopic input, and its recovery from the interacting
source experiment, are distinct steps. The identity gives no such
cancellation for two insertions of the interaction, where connected
intermediate-state correlations enter.
[Curvature square](UnifiedTheory/Audit/KFTensorCubicSquare.lean) ·
[Continuum profile and normalization](SPIN_BLOCK_WAVE_PARENT.md#8-the-remaining-einstein-mismatch-is-explicit)

## Physical interpretation and checks

This is a joint infrared limit of the explicitly engineered *free* spin
family. The lattice, constraint stencil, block structure, and scaling of
the Hamiltonian are inputs. The unit wave speed is set by $U$ and $g$.
For example, adjoining an independent electromagnetic sector with any
speed leaves every tensor calculation above unchanged. Agreement with
the speed of physical light and universal sourcing therefore require
additional dynamics. The estimates likewise do not control an interacting
fixed-capacity phase or derive Einstein's nonlinear equations.

There is an exact test of the current free model's interaction.
The occupation parity $(-1)^N$ reverses every tensor quadrature and commutes
with both $D_R$ and $F_R$. An odd tensor vertex in the linear assignment
of these quadratures to the metric is forbidden for every $R,L$. The
[Einstein vertex comparison](SPIN_BLOCK_WAVE_PARENT.md) gives a nonzero
curvature cubic in that assignment. A derivation of gravity would have to
explain the nonlinear metric, constraints, and coupling to matter.

The [two-wave interaction calculation](TENSOR_WAVE_INTERACTIONS.md)
extends the evolution estimate to arbitrary finite-particle packets. It
also tests the separate curvature-cubic model against the Einstein
forward pole and constructs the missing leading conserved-source response.

The [numerical and algebraic checks](scripts/tensor_wave_volume_limit.py)
use the repository's original stencil and finite-spin matrices at small
capacity. They test the polarization count, scaling of the physical
frequency, number localization, finite-dimensional spectral comparison,
quasimode dressing, and the reference probe normalization.
The large-$L$ claims follow from the inequalities above.
