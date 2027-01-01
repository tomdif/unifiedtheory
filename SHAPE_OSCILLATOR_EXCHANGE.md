# Three swaps preserve every oscillator level

18 December 2026 · UnifiedTheory · [Run the checks](scripts/shape_oscillator_exchange.py) · [Numerical results](data/shape_oscillator_exchange.json) · [Previous Maxwell test](SHAPE_PLANE_MAXWELL.md)

**Result.** An excitation can travel between two different shapes using ordinary oscillator evolution and three full swaps, without measuring or filtering its energy. Let $h$ be the real overlap of the two ground states. Wait $\arcsin(h/2)$ in oscillator units, swap the registers, and repeat the same operation twice more. Every incoming level arrives in the same level of the destination oscillator. The orientation rotates by the geometric angle calculated in the [earlier marker experiment](SHAPE_CLOCK_CONNECTION.md). Midway through the sequence the level can change. The statement is exact at the end and holds for arbitrary superpositions.

A second construction conserves **total** excitation continuously. It uses a stationary interaction between neighboring oscillators. A quarter-period symmetry fixes the balance between position and momentum terms. The equilibrium trace of a ring then produces the two factors needed for a quadratic electric energy. A joint limit yields the compact lattice Hamiltonian of the preceding note. This second result is conditional on a new choice of interaction, graph and scaling.

| Input | What follows |
|---|---|
| Real marker wavefunctions alone | A ground covariance and an overlap. Many Hamiltonians share them. |
| The specific local Hamiltonian of the earlier note | A quarter-period transformation. Isolated sites cannot exchange states. |
| Add the old unfiltered swap and the dwell schedule below | Exact transfer at the end of three swaps, at every occupation. |
| Instead add a symmetry-constrained quadratic interaction | Exact total-number conservation for every time, including for unequal shapes. |
| Put this interaction on independent face rings, tune the couplings and sum over link geometries | The Maxwell kinetic and magnetic coefficients in a specified continuous-time limit, with space still discrete. |

## 1 · The precise input

At fixed transverse area, a shape is a real positive symmetric $2\times2$ matrix $S$ with determinant one. Use $E_S^TE_S=S$ with $\det E_S=1$. In the original upper-half-plane variables, $E_S=v^{-1/2}\left(\begin{smallmatrix}1&u\\0&v\end{smallmatrix}\right)$, $v>0$. Set $\hbar=\omega=1$. The Hamiltonian proposed in [the oscillator note, §1](SHAPE_CLOCK_CONNECTION.md) and its ground state are

$$
 H_S=\tfrac12(p^TS^{-1}p+y^TSy),\qquad
 \psi_S(y)=\pi^{-1/2}e^{-y^TSy/2}.
$$

It becomes the usual planar oscillator in the canonical coordinates $Q=E_Sy$, $P=E_S^{-T}p$. Put $a=(Q+iP)/\sqrt2$ and $N_S=H_S-1$. The latter counts excitations in both modes. The [original two-shear model](TWO_FIBER_VACUUM_SHEAR.md) supplied the static Gaussian. The dynamical calculation here takes the displayed equal-frequency operator as a hypothesis. For example replacing $H_S$ by $\omega_S H_S$ leaves its ground vector unchanged while changing the clock calibration.

Let $A$ be the source shape and $B$ the destination. Define

$$
 h=\langle\psi_B,\psi_A\rangle=\frac2{\sqrt{\det(A+B)}},
 \qquad X=E_B E_A^{-1},\qquad R=\frac h2 (X+X^{-T}).
$$

For $X=\left(\begin{smallmatrix}a&b\\ c&d\end{smallmatrix}\right)$ the last sum has first column $(a+d,c-b)$ and second column $(-(c-b),a+d)$. Its squared column length is $\det(I+X^TX)=4/h^2$. Thus $R\in SO(2)$ and it is precisely the rotation in the earlier real first-level overlap $D=h^2R$. The singular values of $X$ are $e^\ell,e^{-\ell}$ with $h=1/\cosh\ell$. In an instantaneous swap the term mixing annihilators with creators is $(X-X^{-T})/2$, of norm $\sinh\ell$. It vanishes only at equal shapes.

**Scope of the swap.** The register contains the full oscillator wavefunction in laboratory coordinates. The shapes remain attached to their sites. The protocol uses the physical permutation of the two registers before any projection. Repeating a discarded-outcome or postselected operation would destroy the interference used here.

## 2 · The three-swap identity

For one oscillator define its real canonical generator and finite evolution by

$$
 J_S=\begin{pmatrix}0&S^{-1}\\-S&0\end{pmatrix},\qquad
 F_S(t)=\cos t\,I+\sin t\,J_S.
$$

These follow from Hamilton's equations and $J_S^2=-I$. Put $c=\tfrac12\operatorname{tr}(A^{-1}B)=2/h^2-1$. The determinant-one condition in two dimensions gives

$$
 J_AJ_B+J_BJ_A=-2cI .
$$

For example the upper block uses $A^{-1}B+(A^{-1}B)^{-1}=\operatorname{tr}(A^{-1}B)I$. The lower block has the same trace. The adjugate of a two-by-two matrix is linear. Hence the positive shape

$$
 G=\frac h2(A+B),\qquad \det G=1,\qquad
 G^{-1}=\frac h2(A^{-1}+B^{-1})
$$

satisfies $J_G=h(J_A+J_B)/2$ and $H_G=h(H_A+H_B)/2$ on one register. It also obeys $G A^{-1}G=B$. In the frame of $A$ this is the equation for the unique positive square root, so $G$ is the geodesic midpoint. The unnormalized average of the Hamiltonians would run at a different frequency.

The state initially at $A$ experiences $A,B,A$ before the three respective swaps. Write $s=\sin t$, $u=2s/h$. Expansion with $J_AJ_BJ_A=J_B-2cJ_A$ yields the exact identity

$$
 \boxed{F_A(t)F_B(t)F_A(t)=uJ_G+(1-u^2)F_A(t).} \tag{1}
$$

The state initially at $B$ has the reversed labels and the same midpoint. At $t_*=\arcsin(h/2)$ the second term vanishes. Both states experience $F_G(\pi/2)$ and trade places. The schedule never sets an oscillator to shape $G$.

To compare endpoint levels, put $W_S=\mathrm{diag}(E_S,E_S^{-T})$. Direct substitution gives

$$
 W_BJ_GW_A^{-1}=\begin{pmatrix}0&R\\-R&0\end{pmatrix},\qquad
 a_{\rm out}=-i R a_{\rm in}.
$$

There is no creation term. For unequal shapes Eq. (1) shows that $t_*$ is the only successful time in the first quarter period for three equal waits. Equal shapes preserve occupation at every wait and still need the correct phase to realize this particular map.

### The quantum sign and all levels

Quadratic oscillator evolution with the given zero point is a lift of the real canonical flow to the metaplectic double cover. Two lifts of the same matrix differ by a sign. See [de Gosson on lifting Hamiltonian paths](https://arxiv.org/abs/1501.03137). In the connected space of positive endpoint pairs our two lifts are continuous. At $A=B$, $h=1$ and $3t_*=\pi/2$, so the sign is positive everywhere. In particular, on the entire Hilbert space

$$
 e^{-it_* H_A}e^{-it_* H_B}e^{-it_* H_A}=e^{-i\pi H_G/2}.
$$

In the endpoint oscillator bases the map on the level of total occupation $n$ is

$$
 \boxed{(-i)^{n+1}\operatorname{Sym}^n R.} \tag{2}
$$

The common vacuum phase $-i$ is fixed at equal shapes and can also be obtained from the scaled Fourier kernel of the quarter period. Each creation operator contributes the factor $-i$ and the real rotation of its coefficient vector. A direct check below includes that common phase. These equalities initially act on the finite Hermite span and extend by unitarity. No uniform truncation in $n$ is needed. Returning empty residents contribute one additional vacuum phase per edge. On a multiple of four edges both the resident phases and the explicit factors in (2) cancel. There remains exactly the geometric rotation on every level. A triangle can be supplemented by an equal-shape quarter wait on the traveling oscillator, with any resident reference phases accounted for separately.

### What the original action selects

The old edge weight $h^b$ makes $G$ the unique most probable intermediate shape **relative to invariant area**, given two endpoints and two equal edges in that action. Indeed the negative log weight, up to a factor $b$, is the sum of $\log\cosh(d_1/2)$ and $\log\cosh(d_2/2)$ for hyperbolic distances $d_1,d_2$. This function is strictly convex and increasing on the nonnegative half-line. The triangle inequality and equality condition give the unique geodesic midpoint. The finite-$b$ distribution has width. Its maximum alone would give no exact transport theorem. The three swaps bypass this issue.

### One physical clock for a family of different rotations

The [previous fixed-side construction](SHAPE_PLANE_MAXWELL.md) parametrizes shapes by the disk, with $u+iv=i(1+z)/(1-z)$. Use the four vertices

$$
 0,\quad b=\sqrt{k}e^{i\phi},\quad d=2\Re b/(1+k),\quad \bar b
$$

and return to zero. Every side has $h=\sqrt{1-k}$. The net geometric phase is $W=(1-k e^{-2i\phi})/(1-k e^{2i\phi})$. For $k=\sqrt3-1$ the wait is always $\pi/12$, one twenty-fourth of the oscillator period. The four sides take twelve waits, or half a period with ideal instantaneous swaps. Each loop can rotate by up to $2\arcsin k=94.1172^\circ$ in either direction. Two loops already reach the full circle. The pulse timing contains no commanded angle.

At this common overlap a controlled evolution also works for quantum superpositions of static endpoint labels. Each label block has the exact intertwining property at the same time. Coherent control can entangle orientation and shape. Motion of the shape labels during a wait is outside that argument.

**Connection to the film.** The order of a return and a second exchange matters. A single operation seems to lose part of the signal if it is immediately read out. Keeping all the amplitudes makes the unwanted part cancel on the third operation. Once a closed circuit is completed the two circular modes carry opposite angles and their powers carry the integer windings from the [one-button analysis](CLOCK_FILM_UNIFIEDTHEORY.md).

## 3 · Attack the pulse timing at high occupation

For $t=t_*+\epsilon$ let $u=2\sin t/h$, $z=\cos t/h$. Compare the actual one-way map to the ideal one by undoing the latter. Rotations of the two spatial axes reduce the relative canonical map to two independent one-mode transformations with the same annihilation coefficient $\alpha$ and opposite squeeze coefficients. From (1),

$$
 \alpha=\frac{u(3-u^2)}2+i(1-u^2)z,\qquad
 |\beta|=|1-u^2|\sqrt{h^{-2}-1},\qquad
 |\alpha|^2-|\beta|^2=1 .
$$

In fact the polar form of $X$ leaves the diagonal stretch $\operatorname{diag}(e^\ell,e^{-\ell})$ after removal of $R$. In annihilation coordinates the untuned part has coefficient $e^{-it}\cosh\ell$ and opposite creation coefficients of magnitude $\sinh\ell$. Undoing the ideal $-i$ gives the formula above. This is an amplitude for pair creation and annihilation in the linear transformation of operators. It is not a transition probability.

For a thermal incoming register let $\rho_r=(1-r)^2 r^{N_A}$ with $0<r<1$. A sensitive phase test is the magnitude of the interference signal between ideal and actual evolution,

$$
 \mathcal E_r=\left|\operatorname{Tr}(\rho_r U_*^\dagger U_t)\right|
 =\frac{(1-r)^2}{|\bar\alpha-2r+\alpha r^2|}. \tag{3}
$$

One derivation uses the one-mode coherent-state generating function. With unnormalized holomorphic variables its kernel is
$\bar\alpha^{-1/2}\exp[(\beta z_1^2-\bar\beta z_2^2+2z_1 z_2)/(2\bar\alpha)]$
up to the lift sign. The annihilator relation determines the quadratic exponent, and normalization determines the magnitude. Put $z_1=\sqrt r\,\bar w$, $z_2=\sqrt r\,w$ and integrate with $e^{-|w|^2}d^2w/\pi$. The Gaussian determinant is $(1-r/\bar\alpha)^2+r^2|\beta|^2/\bar\alpha^2$. The two axes produce identical factors. Using $|\alpha|^2-|\beta|^2=1$ gives (3). The test program also compares the complex trace near the tuned value against direct Hermite integration.

Write $\delta=1-r$ and $q=4/h^2-1\ge3$. The scaled error regimes for a fixed shape pair are

| Common error per wait | Limit of $\mathcal E_r$ as $r\uparrow1$ |
|---|---|
| Zero | 1 exactly, for every $r$ |
| $o(\delta)$ | 1 |
| $\epsilon/\delta\to k\ne0$ | $[(1-3qk^2)^2+4q^2k^2]^{-1/2}<1$ |
| Fixed sufficiently small nonzero error | 0 |

To verify the critical row, $u=1+\sqrt q\,\epsilon+O(\epsilon^2)$ and $z\to\sqrt q/2$. Use $\Re\alpha-1=-(u-1)^2(u+2)/2$. The real part of the denominator before taking absolute value is $\delta^2+(1+r^2)(\Re\alpha-1)$ and its imaginary part is $-(1-r^2)\Im\alpha$. Divide both by $\delta^2$. The squared limiting denominator exceeds one by $qk^2(4q-6+9qk^2)$. For the previous Maxwell scaling $\delta\propto\sqrt{\tau}$ this gives a single-edge requirement. Recovering an entire interacting path integral with many faulty gates could require stronger control.

At the previous overlap $h=\sqrt{1-1/\sqrt2}$, the wait is 0.2740142 radians of free evolution. A timing offset of 0.001 gives a creation coefficient of magnitude 0.01107, independent of $r$. The echo sees the growing population.

| $1-r$ | Error 0.001 | Error $0.05(1-r)$ | Error $0.05(1-r)^{3/2}$ |
|---:|---:|---:|---:|
| 0.2 | 0.994322 | 0.677020 | 0.901068 |
| 0.01 | 0.384895 | 0.644301 | 0.993081 |
| 0.0004 | 0.004085 | 0.642741 | 0.999718 |
| 0.000016 | 0.00000674 | 0.642679 | 0.999989 |

The proposed exact mechanism has no high-level cutoff. Its precision requirement is substantial.

## 4 · A stationary alternative from the endpoint energies

Consider two sites $i,j$ with shapes $A,B$. Take the real, time-reversal invariant cross interaction

$$
 C_{ij}=y_j^T G y_i+p_j^T G^{-1}p_i,\qquad G=\frac h2(A+B). \tag{4}
$$

This is the polarization of the normalized sum of the original endpoint Hamiltonians. There is another construction. Let $X_i=(y_i,p_i)$ and mix the two complete laboratory registers by the canonical rotation
$(X_i',X_j')=(X_i\cos t-X_j\sin t,X_j\cos t+X_i\sin t)$.
Then
$C_{ij}=-(h/2)\,\partial_t[H_A(X_i')-H_B(X_j')]_{t=0}$.
The derivative is an exchange response. Making it an interaction in the Hamiltonian is a new dynamical choice.

In the local normalized coordinates the two terms have exactly the same matrix,

$$
 E_B^{-T}G E_A^{-1}=E_B G^{-1}E_A^T=R.
$$

Consequently

$$
 C_{ij}=Q_j^T R Q_i+P_j^T R P_i
 =a_j^\dagger R a_i+a_i^\dagger R^T a_j .
$$

Every term moves one quantum and conserves their total. Each site can change its own occupation. The relative phase comes from the rotations in the shape frames. No projection onto any fixed number is required. On the two sites, $\omega(H_A+H_B)-J C_{ij}$ transfers a state completely in time $\pi/(2J)$ for $J>0$, up to the common free phase and a factor $i$ per quantum. Positivity for this isolated pair follows for $0<J<\omega$. This provides a continuous exchange experiment distinct from the three discrete swaps.

### When is this form forced?

Here are the hypotheses used for a uniqueness statement. Assume a cross term bilinear in the two registers, real and invariant under time reversal. Let it transform covariantly under common determinant-$\pm1$ changes of laboratory coordinates, including reflections, and respect exchange of the unordered endpoints. Require invariance under a simultaneous quarter period of the free oscillators.

1. Time reversal removes position–momentum cross terms. Put the midpoint in identity coordinates, then use principal axes. The two shapes are reciprocal diagonal matrices $\operatorname{diag}(s,1/s)$ and $\operatorname{diag}(1/s,s)$.
2. Reflection of one axis preserves both shapes, eliminating off-diagonal entries of each cross tensor. Exchanging axes and endpoints then forces equal diagonals. The two remaining coefficients multiply the position and momentum dot products in these axes.
3. At a quarter period each coordinate pair transforms as $(y,p)\mapsto(S^{-1}p,-Sy)$. Reciprocity of the two shapes exchanges the two dot products. Their coefficients must agree. Transforming back gives exactly (4) up to a scalar function of the endpoint distance.

More generally any real homogeneous quadratic invariant under the quarter-period generator $F$ with $F^2=-I$ is invariant under the full circle. On the span of $v,Fv$ write the quadratic as $a x^2+2bxy+c y^2$. Quarter symmetry gives $a=c$ and $b=0$. This upgrades a discrete condition to continuous number conservation in this class. The free Hamiltonian has this symmetry. Requiring the cross interaction to share it is an assumption. Dropping reflection or allowing oriented couplings changes the classification.

**A sharp boundary.** $x^4-6x^2y^2+y^4$ is invariant under a quarter turn and changes between $(5,0)$ and $(3,4)$. In the oscillator, $(a_+^\dagger)^2(a_-^\dagger)^2$ plus its adjoint is invariant under the free quarter period and mixes levels four apart. This example tests the selection rule, independent of any stabilization of an interacting Hamiltonian. Beyond quadratic order the discrete symmetry permits leakage.

**A second boundary.** If the shape label becomes a quantum register with a bare transition $K_{ji}I$ on the oscillator, the $ji$ block of its commutator with the shape-dependent number is $K_{ji}(N_j-N_i)$, generally nonzero. The argument above holds on fixed shapes or a block-diagonal family of static shapes. A live theory must derive transport during shape changes.

## 5 · Get the thermal weight from the full ring

This is a separate, stationary extension. Give each elementary spacetime square a private ring of $L$ planar oscillators. Adjacent faces share the shape data of their edge, traversed in opposite orientations where appropriate. They have independent oscillator Hilbert spaces. Each ring has Hamiltonian

$$
 \mathcal H=\omega\sum_{i=0}^{L-1} H_{S_i}
       -J\sum_i C_{i,i+1},\qquad 0<J<\omega/2 .
$$

The rotation of the $L$ shape steps has total angle $\theta$. Local changes of frame move all rotations to the closing edge. In the circular basis the two polarizations have opposite twists. Their frequencies are

$$
 \epsilon_{k,\pm}=\omega-2J\cos((2\pi k\pm\theta)/L),\qquad 0\le k<L.
$$

These are positive since the adjacency norm is at most two. The two lists of frequencies are the same after reindexing. The zero-point contribution is constant. With $\lambda=\beta\omega$ fixed, where $\beta$ is the inverse temperature of the auxiliary ring, its normalized partition function is

$$
 W_L(\theta)=\frac{Z_L(\theta)}{Z_L(0)}
   =\prod_{k=0}^{L-1}\left[
   \frac{1-e^{-\beta\epsilon_{k,+}(0)}}{1-e^{-\beta\epsilon_{k,+}(\theta)}}
   \right]^2 . \tag{5}
$$

**Why the factor of two differs from our previous trace.** The earlier traveling oscillator had two circular raising operators. A single directed trace gave one factor $P(\theta)=(1-r)^2/(1-2r\cos\theta+r^2)$ after summing those two occupations. In a stationary ring, each circular polarization has an entire set of spatial modes. Each set produces a full determinant, including paths that go around the ring both ways. This is how one planar oscillator **at every ring site** can generate $P^2$. The number of degrees of freedom and the boundary prescription have changed. Keeping just one circular branch in (5) would halve the logarithm and recover the linear flux failure in the limit. The auxiliary ring is related to [induced bosonic gauge models](https://arxiv.org/abs/math-ph/0305058). No claim of priority is made.

### A uniform estimate at fixed nonzero temperature

Set $\omega/(2J)=\cosh(\alpha/L)$, $r=e^{-\alpha}$, $\alpha>0$. Split each logarithm in (5) into $\log(\beta\epsilon)$ and $f(\beta\epsilon)$ with $f(z)=\log((1-e^{-z})/z)$, regular at zero. For the first contribution use

$$
 \prod_{k=0}^{L-1}(\cosh(\alpha/L)-\cos((2\pi k+\theta)/L))
 =2^{1-L}(\cosh\alpha-\cos\theta).
$$

This follows by writing each factor as $e^{\alpha/L}|1-e^{-\alpha/L}e^{i(2\pi k+\theta)/L}|^2/2$ and multiplying the roots of unity. Thus

$$
 W_L(\theta)=\left[\frac{\cosh\alpha-1}{\cosh\alpha-\cos\theta}\right]^2
 \exp(E_L(\theta))=P(\theta)^2\exp(E_L(\theta)). \tag{6}
$$

For $\lambda=1$ one can bound the second contribution uniformly for all $\alpha>0$. The function $g(x)=f(1-\cos x/\cosh(\alpha/L))$ is analytic on $|\Im x|\le1$. Indeed $z=1-\cos x/\cosh(\alpha/L)$ has $|\Im z|\le\sinh1<1.18$, $-0.55<\Re z<2.55$. The integral $(1-e^{-z})/z=\int_0^1 e^{-uz}du$ has real part at least $e^{-2.55}\cos(1.18)>0$ and modulus at most $e^{0.55}$. Its principal logarithm is bounded in magnitude by 6. Shifting the contour gives $|\hat g_m|\le6 e^{-|m|}$. Sampling on $L$ equally spaced points selects multiples of $L$. Subtract the untwisted sum, use $|1-e^{it}|\le2$ and count both polarizations. This proves

$$
 \sup_\theta |E_L(\theta)|\le \frac{48L e^{-L}}{1-e^{-L}}. \tag{7}
$$

This is the periodic trapezoidal argument described by [Trefethen and Weideman](https://people.maths.ox.ac.uk/trefethen/publication/PDF/2014_149.pdf). It remains valid as the lowest frequency tends to zero because the singular logarithm was separated first. Other fixed $\lambda>0$ admit a smaller strip with $\lambda\sinh c<\pi/2$. No high-temperature limit is needed.

### What a small imbalance does

Multiply the position cross coupling by $1+\eta$ and the momentum cross coupling by $1-\eta$. At zero total angle the uniform mode has position and momentum coefficients $\omega-2J(1\pm\eta)$. For a positive thermal integral at every angle it is necessary and sufficient that

$$
 |\eta|<\frac{\omega}{2J}-1=\cosh(\alpha/L)-1 .
$$

Equality introduces a zero direction. Beyond equality the quadratic Hamiltonian is unbounded below on the zero-angle configuration. At $L=16,\alpha=0.2$ the threshold is $7.8126\times10^{-5}$. Direct matrices at 90% and 110% of it give minimum normalized stiffnesses $+7.8120\times10^{-6}$ and $-7.8120\times10^{-6}$. This criterion concerns one specified imbalance. Exact quarter symmetry forbids it. Other errors can still change the common strength or the shape dynamics.

## 6 · Take the link and time limits together

Use a fixed finite spatial graph of spacing $a$, Euclidean step $\tau$, coupling $g>0$, and $x=\tau/a$. Keep $\beta\omega=1$. The upper case $N$ in this section counts pairs of shape loops, independent of oscillator occupations. Use the [previous pinning and fixed-side measure](SHAPE_PLANE_MAXWELL.md) with $k=1/\sqrt2$ and $2N$ independent uniform bends on each link. This is the earlier geometry control. It uses a different side length from the one-twenty-fourth-period example. Each link has $8N$ sides. Concatenating four links gives $L=32N$ contacts around a face.

Take $N=\max(2,\lceil 2\log_4(1/x)\rceil)$. The earlier Fourier estimate bounds the error of the link density relative to uniform circle measure by $6\cdot4^{-N}=O(x^2)$. In brief, the fixed-side phase has first moment $1/2$ and moments $c_{2j}=c_{2j+1}=(-1)^j{2j\choose j}/(2\cdot4^j)$ for $j\ge1$. Independence raises these to power $2N$. Summing absolute values and using $({2j\choose j}/4^j)^2\le1/(j+1)$ gives the bound. The bend measure, pinning and identification of equal endpoints are part of the model.

Choose the couplings by specifying the desired $\alpha$ separately on temporal and spatial faces,

$$
 \alpha_t=-\log(1-g\sqrt{x}),\qquad
 \cosh\alpha_s=1+2g^2/x,\qquad
 J_\mu=\omega/[2\cosh(\alpha_\mu/L)] .
$$

Use sufficiently small $x$ so that $g\sqrt{x}<1$. These inputs calibrate the speed and coupling of the target field. The model has no prediction here of the observed electric charge.

**Temporal faces.** For the ideal $P^2$ the normalized Fourier coefficients are
$\lambda_n=r^{|n|}(1+|n|(1-r^2)/(1+r^2))$, by convolving two geometric series. The [preceding note](SHAPE_PLANE_MAXWELL.md) established $(1-\lambda_n)/(1-r)^2\to n^2/2$ at every fixed integer $n$. Therefore $-\log\lambda_n/\tau\to g^2n^2/(2a)$. The error (7) is $o(x)$, uniformly even with $\alpha_t$ shrinking. Normalizing the zero mode changes the relative bound by at most another factor $e^{\sup|E_L|}$. Hence the full thermal transfer has the same generator. Its first two electric energies approach a ratio of four.

**Spatial faces.** The main term in (6) is $[1+x(1-\cos\theta)/(2g^2)]^{-2}$. The negative log divided by $\tau$ tends uniformly to $(1-\cos\theta)/(g^2a)$. Again (7) makes a vanishing contribution.

**Gauss constraint and operator control.** In the ideal product with uniform links, temporal link integration selects zero integer flux divergence. This is the source-free Gauss projection. To compare on one fixed Hilbert space, integrate out the shape paths conditional on their link phases and absorb square roots of the spatial link densities on both sides of each time step. The ring weights depend on the paths only through those phases. Normalize the temporal face weights by their uniform zero modes. With finitely many spatial links and faces, the actual positive integral kernel differs pointwise from the ideal one by at most $O(x^2+Le^{-L})$ times the ideal kernel. This follows by multiplying the two-sided relative bounds, including the temporal link densities before integration. The ideal operator is a contraction because it is a product of the Gauss projection, temporal Fourier multipliers of magnitude at most one, and the spatial half weights. Applying the pointwise bound to the absolute value of a vector gives the same operator norm estimate for the difference. Telescoping $O(1/x)$ factors on a fixed time interval makes the accumulated error vanish. At finite $N$ the link measure generally has a remaining nonuniformity.

On the divergence-free subspace the ideal time transfer tends to the identity with the above generator on finite Fourier sums. They form a core for the diagonal energy and remain a core under the bounded spatial potential. The usual contraction product limit, or the argument in [the earlier study, §5](SHAPE_PLANE_MAXWELL.md), gives the Euclidean semigroup of

$$
 H_{\rm eff}=\frac{g^2}{2a}\sum_\ell n_\ell^2+
 \frac1{g^2 a}\sum_p(1-\cos\theta_p),\qquad n_\ell=-i\partial_{\theta_\ell}.
$$

This is the [compact Abelian lattice Hamiltonian](https://arxiv.org/abs/1806.08797). Its small classical oscillations recover the two transverse modes previously tested. The present proof retains fixed spatial spacing, fixed spatial volume and a chosen anisotropic scaling. The auxiliary ring is thermal. Its real-time evolution and the physical time of the effective gauge system are different objects.

### Numerical transfer and its price

Set $a=\omega=\beta=1$, $g=0.83$. The table uses (5) and a discrete Fourier transform of the full spectrum. The magnetic entry is the potential at angle $\pi/2$. The last column is the allowed absolute relative imbalance on the temporal ring. The numerical Fourier experiment uses uniform angle integration. The finite-path discrepancy is bounded separately above.

| $\tau$ | Ring sites | $E_1$ | $E_2/E_1$ | Magnetic entry | Imbalance threshold |
|---:|---:|---:|---:|---:|---:|
| $2^{-4}$ | 128 | 0.428839 | 3.313232 | 1.419629 | $1.65\times10^{-6}$ |
| $2^{-8}$ | 256 | 0.363038 | 3.802736 | 1.449536 | $2.16\times10^{-8}$ |
| $2^{-12}$ | 384 | 0.348961 | 3.948789 | 1.451461 | $5.78\times10^{-10}$ |
| $2^{-16}$ | 512 | 0.345569 | 3.987073 | 1.451581 | $2.01\times10^{-11}$ |
| Limit | unbounded | 0.344450 | 4 | 1.451589 | 0 |

The temporal minimum frequency obeys $\epsilon_{\min}/\omega=1-\operatorname{sech}(\alpha_t/L)\sim g^2x/(2L^2)$. Zero-holonomy thermal occupation of each soft mode grows like $2L^2/(g^2x)$ at this temperature. Detailed phase transfer is exact for the balanced quadratic model. The gap closes and the number of degrees of freedom grows. This is a genuine cost.

## 7 · Verification and decision

* For 512 pairs the lab-frame exponentials and the real first-excitation overlap agreed within $5.4\times10^{-14}$ in maximum matrix entry. The largest unwanted creation entry after the three swaps was $2.8\times10^{-14}$ or less. The median single-swap creation block norm was 0.821.
* Direct Hermite quadrature on two reciprocal squeeze axes used 36 input states with occupations 0 through 5 on each axis. With 96 intermediate levels per axis the maximum matrix error on this block was below $2.6\times10^{-14}$, including the phase. Nine detuned complex thermal comparisons agreed within $8\times10^{-15}$. Both are finite tests of the independent all-level argument.
* At the old fixed overlap, a filtered first-excitation swap succeeds with probability $h^6\simeq0.02513$ on one side. Sixteen four-sided loops would retain about $4.06\times10^{-103}$ probability without subdivisions. The exact three-swap circuit has unit success probability at perfect calibration. The tests include 65 old loops and 129 loops with the common one-twenty-fourth-period wait.
* On rings of 4, 8, 16 and 32 sites, direct laboratory position and momentum matrices reproduced the predicted frequencies within $2.5\times10^{-13}$. The 512-site study used the closed spectral formula after these checks. The script also tests the imbalance threshold, pure position coupling, exchange response and exact quarter symmetry.

### Formal scope

The 32 declarations below compiled with Lean 4.28.0 and warnings as errors. The dependency reports list only standard Lean axioms.

| Module | Checks | Scope |
|---|---:|---|
| [OscillatorExchange](UnifiedTheory/Audit/OscillatorExchange.lean) | [7](scripts/CheckOscillatorExchange.lean) | Noncommuting pulse identity, midpoint square, tuning and coefficient algebra |
| [OscillatorFrames](UnifiedTheory/Audit/OscillatorFrames.lean) | [10](scripts/CheckOscillatorFrames.lean) | Adjugate, determinants, anticommutator, relative rotation and balance |
| [OscillatorThermal](UnifiedTheory/Audit/OscillatorThermal.lean) | [8](scripts/CheckOscillatorThermal.lean) | Rescaled thermal denominator limit, critical defect, positivity, factor identities and generator error |
| [OscillatorSymmetry](UnifiedTheory/Audit/OscillatorSymmetry.lean) | [7](scripts/CheckOscillatorSymmetry.lean) | Midpoint axes, quarter symmetry, scalar balance, quartic counterexample and exchange derivative |

The quantum lift, thermal trace integrals, analytic Fourier estimate, geometry averaging and semigroup limit are written arguments. The proof modules check specified identities and limits within those arguments. The executable experiment is a model calculation, with no experimental observations used.

**Decision.** The earlier need to project the marker onto a fixed energy at every step can be removed. The three-swap route uses the earlier oscillator and permutation with a specified timing rule. The stationary route uses an additional symmetry-constrained quadratic interaction and yields the effective field under the stated thermal and geometric choices. The static marker covariance does not select either dynamics on its own. To distinguish the stationary mechanism physically, test whether the actual exchange has equal transformed position and momentum couplings and whether the leading interaction beyond quadratic order allows changes of four quanta. A nonzero such term would defeat a claim of exact level protection based only on the quarter turn.
