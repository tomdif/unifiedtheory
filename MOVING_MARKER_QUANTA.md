# What moves when the marker moves?

18 December 2026 · UnifiedTheory working paper · [Test program](scripts/moving_marker_quanta.py) · [Results](data/moving_marker_quanta.json) · [Previous exchange study](SHAPE_OSCILLATOR_EXCHANGE.md)

**A moving shape can generate the very four-quantum transition that the previous study left open.** Keep an oscillator in laboratory coordinates as the shape changes. The hyperbolic kinetic term takes the vacuum to two quanta of each circular polarization with generator entry $-\kappa/2$. Here $\kappa$ is the coefficient of shape kinetic energy. The two shears reinforce each other. The transition carries zero net circular charge and survives quarter-turn symmetry.

**Preventing that transition still leaves a field test.** Averaging the generator over three clock phases cancels the mixing and adds a quadratic occupation cost relative to parallel transport. Carrying the oscillator with the frame avoids that extra cost. Even then one moving shape on a path with zero net added rotation can spoil the Maxwell limit. For a range of motion rates the energy ratio for doubling flux tends to four while the two energies diverge.

The [original Gaussian construction](TWO_FIBER_VACUUM_SHEAR.md) specified a ground overlap. The action on a full oscillator as its shape moves remains a model choice. This note compares three choices. The earlier timed-swap identity at fixed endpoints remains exact.

## 1 · Extend the old geometry transfer

The shape $s=(u,v)$ has $v>0$, metric $(du^2+dv^2)/v^2$, measure $d\mu$ and distance $r$. Its determinant-one positive matrix $S=E^TE$ has $\det E=1$. The laboratory oscillator of the [earlier note](SHAPE_CLOCK_CONNECTION.md) has

$$
 H_S=\tfrac12(p^TS^{-1}p+y^TSy),\quad
 \psi_S(y)=\pi^{-1/2}e^{-y^TSy/2},\quad
 h=\langle\psi_{S'},\psi_S\rangle=\operatorname{sech}(r/2).
$$

Write $a_+,a_-$ for circular annihilators in the local normalized coordinates $Ey,E^{-T}p$. Use occupations $p_+,p_-$, total $N=p_++p_-$ and circular charge $m=p_+-p_-$. A shape-frame rotation by $\phi$ acts with phase $e^{im\phi}$. A free oscillator phase $\chi$ acts with $e^{-iN\chi}$ after dropping the common zero point. Those two circles give different selection rules.

The earlier continuum family used the positive unexcited transfer

$$
 T_B(s',s)=h(s',s)^{2B}/c_B,\quad c_B=4\pi/(B-1),\qquad B>1 ,
$$

with $2B$ temporal marker copies and step $1/B$. Here take an unfiltered oscillator over this shape register. First use $T_B\otimes I_{\rm lab}$ in the common laboratory Hilbert space before changing to local frames. Scale the generator as $\kappa B(I-T_B)$. Shape potentials and a local energy diagonal in the instantaneous basis add no direct vacuum-to-four matrix element.

### Finite-step amplitude

Evaluate at the center of a geodesic disk on an input section equal to the local vacuum at every shape. A smooth cutoff equal to one near the output changes the small-step expansion by an exponentially small tail. The uncut row integral does not require a normalizable constant state on the entire plane.

Take the output shape to be identity. The input has eigenvalues $\lambda,\lambda^{-1}$. In the product of the two Gaussian wavefunctions divided by the overlap, the covariance eigenvalues are $a=1/(1+\lambda)$ and $b=\lambda/(1+\lambda)$. The balanced two-quantum radial polynomial is proportional to $1-|y|^2$, with zero mean. The normalized four-quantum state $|2,2\rangle$ has radial polynomial $L_2(|y|^2)=1-2|y|^2+|y|^4/2$. Thus

$$
 \langle 2,2;I\mid 0,0;S\rangle
 =h\left[1-2(a+b)+\tfrac12(3a^2+2ab+3b^2)\right]
 =\tfrac h2(a-b)^2=\tfrac h2\tanh^2(r/2).
$$

Every direction has the same sign. With $Y=\tanh^2(r/2)$ the normalized scalar row has radial density $(B-1)(1-Y)^{B-2}dY$. The vacuum and four-quantum entries are therefore

$$
 A_0=\frac{B-1}{B-1/2},\quad
 A_4=\frac{B-1}{2(B-1/2)(B+1/2)},\quad
 \frac{A_4}{A_0}=\frac{1}{2B+1}.
$$

The per-step amplitude shrinks while the number of steps per unit time grows. The generator entry **$-\kappa B A_4\to-\kappa/2$** survives refinement.

For a further check, the Laguerre generating function yields $\sum_{j\ge0} t^j\mathbb E L_j(|y|^2)=(1-Yt^2)^{-1/2}$. Only even radial indices survive. The ratio of the integrated element at radial index $2k$ to the vacuum is $\binom{2k}{k}k!/[4^k(B+1/2)_k]$ with rising factorial in the denominator. The eight-quantum term disappears at generator order.

| $B$ | $A_4/A_0$ | $-B A_4$ |
|---:|---:|---:|
| 2 | 0.200000 | −0.266667 |
| 8 | 0.058824 | −0.439216 |
| 64 | 0.007752 | −0.492218 |
| 4096 | 0.000122 | −0.499878 |

The code checks 1,035 Gaussian integrals and uses a separate Cartesian Hermite expansion. A four-direction stencil applied to physical overlaps gives −0.4999918 at spacing 0.0075. The coefficient has generator units. A probability requires a time and a state.

## 2 · Every occupation level

In the moving frame the lab derivative is $D=\nabla+S_{\rm sh}$. Here $\nabla$ transports rotations, preserving $N$, and $S_{\rm sh}$ changes it by two. At a point take hyperbolic orthonormal tangent axes and a frame with vanishing rotation there. In Cartesian creation variables $X,Y$ the raising parts of the two shear derivatives are $(X^2-Y^2)/4$ and $2XY/4$ up to signs. The diagonal geodesic $E=\operatorname{diag}(e^{r/2},e^{-r/2})$ gives half the difference of the dilation generators. Rotating the axes by 45 degrees gives the other shear.

$$
 \frac{(X^2-Y^2)^2+(2XY)^2}{16}
 =\frac{(X^2+Y^2)^2}{16}
 =\frac{(a_+^\dagger)^2(a_-^\dagger)^2}{4}.
$$

The positive laboratory kinetic operator is $-\kappa\Delta$. Its part raising $N$ by four is the negative of this sum times $\kappa$. Differentiating a connection coefficient or the shape envelope changes occupation by at most two. Hence as an operator on smooth compactly supported envelopes,

$$
 \langle p_++2,p_-+2|H_{\rm lab}|p_+,p_-\rangle
 =-\frac{\kappa}{4}\sqrt{(p_++1)(p_++2)(p_-+1)(p_-+2)}\,I . \tag{1}
$$

The incoming and outgoing charges coincide. For a normalized vacuum envelope in the generator domain, strong differentiation of the unitary evolution gives **real-time probability $\kappa^2 t^2/4+o(t^2)$** for this particular final sector. Other sectors, including two-quanta with a changing envelope, may also contribute to total leakage.

### The unavoidable diagonal of a phase average

Write $P=a_+^2$, $M=a_-^2$. One choice of tangent signs gives the shear generators $(P+M-P^\dagger-M^\dagger)/4$ and $i(P-M+P^\dagger-M^\dagger)/4$. The occupation-preserving terms in the negative sum of their squares are

$$
 V_{\rm sh}=\tfrac18(PP^\dagger+P^\dagger P+MM^\dagger+M^\dagger M)
 =\frac{p_+^2+p_++p_-^2+p_-+2}{4}
 \ge\frac{N^2}{8}+\frac12 . \tag{2}
$$

For balanced $p_+=p_-=n$ the diagonal is $[n(n-1)+(n+1)(n+2)]/4$. The two outgoing off-diagonals are precisely the negatives of those two weights. The shear-square term on that tower has difference form $\sum_n (n+1)(n+2)|f_{n+2}-f_n|^2/4$. Deleting the transitions and retaining the diagonal changes the energy.

## 3 · The one-button test distinguishes two kinds of protection

Conjugate by $e^{-2\pi i jN/q}$ and average over $j=0,\dots,q-1$. As in the [film analysis](CLOCK_FILM_UNIFIEDTHEORY.md), a winding survives exactly when it is divisible by $q$. The lab kinetic generator has number differences $0,\pm2,\pm4$. A fourfold phase average retains (1). Three phases remove both nonzero differences. Eight phases do so as well.

Write $\mathcal P_q$ for that average, acting on oscillator fibers, including those of one-forms. On the smooth core,

$$
 (\mathcal P_4 D)^*(\mathcal P_4 D)=\nabla^*\nabla,\qquad
 \mathcal P_3(D^*D)=\nabla^*\nabla+V_{\rm sh}. \tag{3}
$$

The first prescription transports the frame before forming the positive kinetic energy. The second averages the energy after it has been formed. Every convex phase average that removes the mixing retains the same positive diagonal. These are statements about the indicated generators. Rapid switching would require its own dynamical control. A finite-step propagator can have higher occupation differences.

| Operation | Vacuum to balanced four, divided by $\kappa$ | Extra diagonal at occupations 7 and 7, divided by $\kappa$ |
|---|---:|---:|
| Lab kinetic energy | −1/2 | 28.5 |
| Average energy over four phases | −1/2 | 28.5 |
| Average energy over three phases | 0 | 28.5 |
| Follow the frame before forming energy | 0 | 0 |

The last row still has shape kinetic energy. The [previous three swaps](SHAPE_OSCILLATOR_EXCHANGE.md) implement $(-i)^{N+1}\operatorname{Sym}^N R$ on the traveling state. Waiting an inverse quarter period, equivalently three quarters of a period, removes its dynamic phase. Ground-resident phases are common and must be included or calibrated in an interference experiment. After phase removal the rotation implements parallel transport. In 61 reversed paths the creation term and return-matrix error after accounting for the known phase stayed below $2.0\times10^{-15}$. This uses controlled endpoints.

### A separate finite-step problem

The symmetric kernel $T_B U^m$ with $U$ the geodesic phase preserves number, but positivity of the integral operator can fail. At disk points $0,0.08,0.08i$ and $B=3,m=7$ the unnormalized three-point matrix has least eigenvalue −0.002716. Its adjoint times itself has least eigenvalue about $7.38\times10^{-6}$. One can use the covariant heat operator directly. Alternatively use two half steps $K^*K$ of the symmetric contraction. On each smooth finite-charge core these have the same generator after rescaling the time, by $I-K^2=(I+K)(I-K)$, strong convergence to identity and the covariant expansion of the [earlier continuum calculation](SHAPE_CLOCK_CONNECTION.md). This gives no error bound uniform over all charges. The test below specifies the continuous covariant kinetic energy.

## 4 · Change only one marker on the previous ring

Can the protected moving marker survive the growth of occupations needed in the [stationary Maxwell construction](SHAPE_OSCILLATOR_EXCHANGE.md)? The following test isolates a new effect while preserving the entire frozen twist spectrum.

Insert two sites at a reference shape $O$ to give the sequence $O\to s\to O$. Hold every other shape fixed. The first of the inserted sites, $s$, can move over the square $\Omega=(-1/2,1/2)\times(1/2,3/2)$ of the upper half-plane with Dirichlet boundary conditions. Set $O=(0,1)$. In the radial gauge both links have identity rotation at every $s$. This excursion adds **zero** loop angle, independent of the mobility. The length $L$ includes both extra sites. The frozen control has exactly the same length.

Use oscillator frequency and auxiliary inverse temperature one. Denote the total twist supplied by the remaining links by $\theta\in[-\pi,\pi]$. Let $F_\theta$ be the number-conserving frozen ring energy, dropping constant zero points. Its one-particle matrices $K_\pm$ have diagonal 1 and nearest-neighbor entries $-J$ with opposite twists. Each polarization has spectrum

$$
 \epsilon_{j,\pm}=1-\cos((2\pi j\pm\theta)/L)/\cosh(\alpha/L),\quad
 J=1/[2\cosh(\alpha/L)].
$$

By a shape-independent frame change, the remaining rotation can be put on one link. At fixed $s$ there is no dependence of $F_\theta$ on that coordinate. The shape wavefunction is a vector in the oscillator Fock space. The mobile operator on this space is

$$
 G_m=\kappa(d-im\mathcal A)^*(d-im\mathcal A)+V,\qquad
 V=-6\log h(O,s),\qquad
 \mathcal A=-\frac{\operatorname{Im}(\bar z\,dz)}{1-|z|^2},\quad
 z=\frac{u+iv-i}{u+iv+i}.
$$

Here $d\mathcal A=-d\mu/2$, where $d\mu=du\wedge dv/v^2$ as oriented area. The potential is the cost of the two pinned edges at the old multiplicity three. It obeys $0\le V\le3\log(5/4)$. The local observable $m=n_{0,+}-n_{0,-}$ commutes with the oscillator count but generally does not commute with $F_\theta$. The calculations below retain that distinction.

Test the two Hamiltonians

$$
 H_\parallel(\theta)=F_\theta+G_m,\qquad
 H_3(\theta)=F_\theta+G_m+\kappa V_{\rm sh}(n_{0,+},n_{0,-}).
$$

Define them by their positive form sums, equivalently sector by sector in total number. Only one oscillator at site zero receives the indicated shape terms. The choice of one mobile contact with a bounded patch is a controlled extension of the frozen ring. It does not assume that all geometry in UnifiedTheory behaves like this patch.

### Statement of the field test

Let $x=\tau/a$ be dimensionless Euclidean time, $0<g$ fixed, $L=32\max(2,\lceil2\log_4(1/x)\rceil)+2$ and $\alpha=-\log(1-g\sqrt x)$ on temporal faces, as in the preceding note with two extra sites. Assume $0<\kappa\le1$. Write $Z_\bullet(\theta)=\operatorname{Tr} e^{-H_\bullet(\theta)}$, $Z_F(\theta)=\operatorname{Tr} e^{-F_\theta}$ and $Z_s=\operatorname{Tr}e^{-G_0}$. With $Y=2(1-\cos\theta)$, $d_0=x+Y$, $W_\bullet=Z_\bullet/(Z_s Z_F(0))$, the estimates in §§5–6 give

$$
 \boxed{
 \frac{c x^2}{(d_0+\kappa L)^2}\ \le W_\parallel(\theta)
 \le\ \frac{C x^2}{d_0(d_0+\kappa L)},\qquad
 W_3(\theta)\asymp\frac{x^2}{(d_0+\sqrt\kappa L)^2}.} \tag{4}
$$

The positive constants are independent of $x,\theta,\kappa$ for sufficiently small $x$ with this fixed patch, potential and coupling. The symbol $\asymp$ means upper and lower bounds by constant multiples. Neither comparison function is a numerical simulation of the full ring.

Normalize the Fourier coefficients by their zero mode, $\lambda_n=\int W_\bullet\cos(n\theta)/\int W_\bullet$. They are real by circular interchange and conjugation. When positive the dimensionless energy is $aE_n=-\log\lambda_n/x$. A Maxwell limit requires $(1-\lambda_n)/x\to g^2 n^2/2$.

| Choice | Frozen coefficient recovered if | Unit defect divided by $x$ diverges if |
|---|---|---|
| Parallel transport | $\kappa L/x\to0$ | $\kappa L/x\to\infty$ |
| Three-phase energy average | $\sqrt\kappa L/x\to0$ | $\sqrt\kappa L/x\to\infty$ |

These are separated asymptotic regimes. The crossover coefficient for a finite nonzero limit of either control parameter is left open. In particular, fixed positive mobility fails both tests. The easy-to-miss failure occurs when the relevant width correction tends to zero more slowly than $x$. Then **$E_2/E_1\to4$ and $E_1\to\infty$ simultaneously**. For example $\kappa=x$ gives this behavior in both models. See §7.

## 5 · Upper bounds from charge and from occupation

### Frozen quantities

Write $\rho=\langle n_{0,+}\rangle_F=\langle n_{0,-}\rangle_F$. The exact result from the stationary ring, with $r_0=e^{-\alpha}$, gives

$$
 \frac{Z_F(\theta)}{Z_F(0)}
 =\left[\frac{(1-r_0)^2}{(1-r_0)^2+r_0 Y}\right]^2
 \exp(O(L e^{-L}))\asymp \frac{x^2}{d_0^2}.
$$

The uniform error bound in §5 of the [stationary derivation](SHAPE_OSCILLATOR_EXCHANGE.md) follows by removing the singular logarithm before the periodic quadrature. It still holds for the longer ring. The normalized first derivative of the log of the twisted spectral product gives the diagonal resolvent at either hand,

$$
 R=(K_\pm^{-1})_{00}=\coth(\alpha/L)\frac{\sinh\alpha}{\cosh\alpha-\cos\theta}
 \asymp L/d_0.
$$

Indeed the normalized sum of $1/(\cosh t-\cos((2\pi j+\theta)/L))$ equals $\sinh(Lt)/[\sinh t(\cosh(Lt)-\cos\theta)]$. The mean $\rho$ uses $1/(e^\epsilon-1)$ in place of $1/\epsilon$. Their difference is bounded by one on the positive axis, so $R-1\le\rho\le R$. In the temporal regime $R$ diverges uniformly. Each local hand has a geometric number distribution of mean $\rho$ and the two are independent in the frozen state. To see this, diagonalize the positive one-particle matrix. A single thermal bosonic mode of mean $b$ is the mixture of coherent vectors with centered circular complex Gaussian variance $b$, by expanding their number coefficients and integrating in polar coordinates. A unitary change of modes preserves coherent products and transforms the Gaussian covariance. Its contact marginal has the claimed mean and law.

### The curvature bound

For a fixed integer charge $m$, the two covariant derivatives in $u,v$ have a commutator given by $-im\,d\mathcal A$. In two dimensions the hyperbolic factor cancels in the derivative form. Expand the nonnegative squares $\|(D_u\pm iD_v)f\|^2_{du\,dv}$ with Dirichlet conditions. The signed cross term has magnitude $|m|\|f\|^2_{d\mu}/2$. Hence
$G_m\ge\kappa |m|/2$. This bound applies before adding the oscillator hopping. It would be incorrect to diagonalize the hopping and local charge simultaneously.

The magnetic heat kernel in absolute value is bounded by its scalar counterpart. In this smooth bounded patch the killed Brownian path representation has a phase of modulus one along each path, giving this [diamagnetic semigroup inequality](https://arxiv.org/pdf/2004.09782#page=2). In particular $\operatorname{Tr}e^{-G_m}\le Z_s$. Splitting the exponential into halves and using the gap gives

$$
 \operatorname{Tr}e^{-G_m}\le e^{-\kappa|m|/4}\operatorname{Tr} e^{-G_0/2}
 \le C e^{-\kappa|m|/4}Z_s . \tag{5}
$$

The ratio of scalar traces stays bounded by comparison with flat square Dirichlet eigenvalues, since $1/4\le v^2\le9/4$ and $V$ is bounded. For $\kappa<1/(9\pi)$ an explicit choice is

$$
 C_\kappa=\frac{2/(\pi\kappa)}
 {(4/5)^3\big(1/(3\sqrt{\pi\kappa})-1\big)^2}.
$$

For the numerator bound each one-dimensional Gaussian sum by the integral starting at zero. For the denominator subtract one from the corresponding integral before squaring. At $\kappa=0.001$ this gives $C_\kappa<50.81$.

### Retain the noncommutation

The [Golden–Thompson bound for form sums](https://arxiv.org/pdf/1109.5889#page=5) gives $Z_\parallel\le\operatorname{Tr}(e^{-F_\theta/2}e^{-G_m}e^{-F_\theta/2})$. Apply it first within each finite total-number sector, then sum. The charge distribution *on the upper-bound side* is now the frozen distribution. Put $q=\rho/(1+\rho)$ and $f=1-e^{-\kappa/4}$. The difference of two independent geometric occupations has probability $q^{|j|}/(1+2\rho)$ at integer $j$. By (5),

$$
 R_\parallel:=\frac{Z_\parallel}{Z_s Z_F(\theta)}
 \le \min\left(1,C_\kappa\frac{1+(2-f)\rho}{(1+2\rho)(1+f\rho)}\right)
 \lesssim (1+\kappa\rho)^{-1}. \tag{6}
$$

Use the uniform scalar trace constant in place of $C_\kappa$ when outside its range. At $g=0.83$, $x=2^{-16}$, $L=514$, $\kappa=0.001$ and $\theta=0$, the frozen contact mean is $9.7478\times10^7$ per polarization, giving $R_\parallel<0.00209$. This upper bound concerns an unnormalized weight relative to the matched product. Only the angular comparison in §7 yields the field conclusion.

For $H_3$ the extra cost commutes with $G_m$. Apply the same inequality and retain the cost in (2). Dropping the positive linear and constant terms, each hand contributes at most
$\min(1,(1+\rho)^{-1}\sum_{j\ge0}e^{-\kappa j^2/4})\lesssim (1+\sqrt\kappa\,\rho)^{-1}$.
Multiply both hands. This proves the upper sides of (4).

## 6 · Lower bounds that keep the oscillator and shape correlated

The following argument is needed because an upper bound alone cannot control a normalized flux gap. Let the contact occupation be $N_0=n_{0,+}+n_{0,-}$. Use the auxiliary frozen Gibbs state $\rho_t$ with extra energy $t N_0$ and partition function $Z_t$. Here $t\ge0$ is a trial detuning. The rank-one resolvent identity gives either local mean
$\rho(t)\le R/(1+tR)$. Differentiating the log partition function and integrating,

$$
 \log(Z_t/Z_F)=-2\int_0^t\rho(s)\,ds\ge -2\log(1+tR). \tag{7}
$$

**Three phases.** Use the product of $\rho_t$ and the scalar shape Gibbs state as a trial density in the [Gibbs variational inequality](https://arxiv.org/pdf/1109.5889#page=5). The scalar Gibbs state has a real eigenbasis. In expectation the magnetic cross derivative vanishes, and the remaining extra term is bounded by $\kappa\|\mathcal A\|_\infty^2\langle m^2\rangle_t$ using the metric norm. The independent geometric variables have $\langle m^2\rangle_t=2\rho(t)(1+\rho(t))$ and $\langle V_{\rm sh}\rangle_t=\rho(t)^2+\rho(t)+1/2$. Dropping the favorable $t\langle N_0\rangle_t$ yields

$$
 \frac{Z_3}{Z_sZ_F}\ge (1+tR)^{-2}
 \exp[-C\kappa(1+\rho(t)^2)].
$$

Choose $t=\sqrt\kappa$ for the lower comparison of (4). With $t=0$ the ratio tends to one uniformly if $\sqrt\kappa L/x\to0$.

**Parallel transport.** Using that same uncorrelated trial would discard its advantage. Partition the square into equal Dirichlet boxes with side $\ell$ up to a factor two. Denote the direct sum scalar thermal state on these boxes by $\sigma_\ell$ and its partition function by $Z_\ell$. The following estimates follow from Dirichlet bracketing.

* For $\ell\asymp\sqrt\kappa$ the ratio $Z_\ell/Z_s$ is bounded below by a positive constant. There are order $1/\kappa$ cells, each contributing at least its lowest mode at bounded energy, and $Z_s=O(1/\kappa)$.
* If $\ell\to0$ and $\sqrt\kappa/\ell\to0$, the ratio tends to one. On each cell bound $v^2$ and $V$ by their extrema in the Rayleigh quotient. Flat square Dirichlet sums have leading trace $\ell^2/(4\pi\kappa v^2)$ with relative boundary error $O(\sqrt\kappa/\ell)$. Neumann bracketing supplies the upper side for the full square with the same leading term. The extrema vary by $O(\ell)$. Summing gives the common leading term $(4\pi\kappa)^{-1}\int_\Omega e^{-V}d\mu$.

Expand $\rho_t$ into its positive Gaussian mixture of coherent states $|z\rangle$, now using $z$ for the full vector of amplitudes. At the contact let $\mu_z=|z_+|^2-|z_-|^2$, $\nu_z=|z_+|^2+|z_-|^2$. Conditional on $z$, the two occupations are independent Poisson variables. Their difference has mean $\mu_z$ and variance $\nu_z$. In each box with center $s_b$, conjugate the scalar state by multiplication by
$\exp(i\mu_z\,\mathcal A(s_b)\cdot(s-s_b))$. Call the result $\sigma_z$. Average $|z\rangle\langle z|\otimes\sigma_z$ over the same Gaussian law.

This trial has oscillator marginal $\rho_t$ and entropy at least $S(\rho_t)+S(\sigma_\ell)$. Indeed the conditional entropy of the shape given the oscillator is concave. Equivalently apply [joint convexity of quantum relative entropy](https://arxiv.org/abs/2302.04809) against the product of the conditional oscillator state and a fixed faithful scalar shape state, then cancel the scalar expectation. For continuous mixtures the integral inequality follows by lower semicontinuity and convexity. At fixed parameters all energy expectations are finite because the coherent variables have finite fourth moments and the box boundaries are Dirichlet.

The conditional kinetic cost above the scalar state is bounded by $C\kappa(\ell^2\mu_z^2+\nu_z)$. In fact the derivative of the conjugating phase cancels the mean connection at the box center. The remaining mean is bounded by its spatial variation, while the variance multiplies the bounded connection squared. Gaussian averaging gives $\mathbb E\mu_z^2=2\rho(t)^2$ and $\mathbb E\nu_z=2\rho(t)$. Consequently

$$
 R_\parallel\ge \frac{Z_\ell}{Z_s}(1+tR)^{-2}
 \exp[-C\kappa(\ell^2\rho(t)^2+\rho(t))]. \tag{8}
$$

Take $t=\kappa$, $\ell\asymp\sqrt\kappa$ to get the lower comparison of (4). For the frozen coefficient take $t=0$ and $\ell^2\asymp x/L$. When $\kappa L/x\to0$ the box ratios tend to one and the exponent tends to zero uniformly in twist. The diamagnetic upper bound is one. This proves recovery without an oscillator cutoff.

## 7 · Detect the false positive after normalization

All angular integrals below use $d\theta/(2\pi)$. Define $M=\int W$, $D=\int(1-\cos\theta)W$, $S=\int(1-\cos\theta)^2W$. The two exact diagnostics are

$$
 1-\lambda_1=D/M,\qquad
 \frac{1-\lambda_2}{1-\lambda_1}=4-2S/D. \tag{9}
$$

Use $b=x+\kappa L$ for parallel transport and $b=x+\sqrt\kappa L$ for the three-phase average. The standard integrals needed here follow by substituting $\tan(\theta/2)$ and differentiating in $b$,

$$
 I(b)=\int\frac1{b+Y}=\frac1{\sqrt{b(b+4)}},\qquad
 \int\frac1{(b+Y)^2}=\frac{b+2}{[b(b+4)]^{3/2}},\qquad
 \int\frac{1-\cos\theta}{(b+Y)^2}=\frac1{\sqrt b(b+4)^{3/2}} .
$$

For both models, (4) implies

$$
 M\le Cx^2 I(x)/b,\quad
 D\ge c x^2/[\sqrt b(b+4)^{3/2}],\quad
 S\le C x^2/4 .
$$

Thus $(1-\lambda_1)/x\ge c'\sqrt{b/x}/(b+4)^{3/2}$. If $b/x\to\infty$ this diverges. For $b\le1$ use the bounded denominator directly. For $b>1$ the lower bound is at least a constant times $1/(\sqrt x\,b)$ and $b=O(\log(1/x))$. In the three-phase model the matching comparisons in (4) give the stronger $1-\lambda_1\asymp b/(b+2)$.

If $b\to0$, the lower estimate on $M$ from (4) is of order at least $x^2 b^{-3/2}$ and $D\le C x^2 I(b)/2$ because $Y/(x+Y)\le1$. Hence $\lambda_1\to1$ and $S/D=O(\sqrt b)$. By (9) also $\lambda_2\to1$ and the defect ratio tends to four. Replacing the defects by their negative logarithms gives the same ratio. Whenever $b\to0$ and $b/x\to\infty$, the unit energy diverges and the doubling test passes. For the other failure regimes we claim divergence of the unit defect divided by $x$. A nonpositive Fourier coefficient would itself preclude the proposed positive energy description.

There is no missing factor of the small time step in the success test. The recovery bounds $Z_\bullet/(Z_sZ_F)=1+o(1)$ are uniform. Since $1-\cos(n\theta)\ge0$, its weighted integral has relative error $o(1)$, as does the mass. The normalized defect inherits the frozen coefficient at every fixed integer $n$, namely $(1-\lambda_n)/x\to g^2n^2/2$ from the [previous flux calculation](SHAPE_PLANE_MAXWELL.md). Spatial faces may be kept frozen. If the same contact is added on spatial faces with $\cosh\alpha_s=1+2g^2/x$, the ratio $\alpha_s/L$ stays bounded away from zero, so $\rho=O(1)$. The uncorrelated trial then costs $O(\kappa)=o(x)$ in both success regimes. This retains the earlier magnetic potential. These are fixed-mode tests with a prescribed temporal and spatial calibration.

### An example with identical shape mobility

Take $\kappa=x^{3/2}$. On the same logarithmic length schedule,
$\kappa L/x=\sqrt{x}L\to0$ but $\sqrt\kappa L/x=L/x^{1/4}\to\infty$. Therefore the parallel model recovers the old electric energy. The three-phase model sends both low energies to infinity in the ratio four. **Testing only occupation leakage and the energy ratio would label both models successful.** Absolute energy against the same clock distinguishes them.

### What clock does the old shape transfer use?

The earlier [shape continuum calculation](SHAPE_CLOCK_CONNECTION.md) takes $2B$ temporal markers and assigns one transfer step duration $1/B$. In those units the shape Laplacian has coefficient one. If the gauge step $x$ is that same step, $B=1/x$ and the mobile test has $\kappa=1$. This is a fixed-mobility failure in both protected models.

More generally a single scalar row per step $x$ gives the leading kinetic coefficient $\kappa=1/(Bx)$ on fixed smooth test states. Translating the success regimes into this parameterization gives

$$
 \text{parallel transport}\quad B\gg L/x^2,\qquad
 \text{three phases}\quad B\gg L^2/x^3 ,
$$

where $\gg$ here means that the ratio must grow without bound for the stated sufficient regime. At $x=2^{-16}$ and $L=514$ the comparison scales for $B$ are $2.21\times10^{12}$ and $7.44\times10^{19}$, versus the original $65{,}536$. These are crossover scales of the leading generator, not exact finite-step resource minima. The transfer counts $2B$ copies. The row expansion on fixed states does not authorize an interchange of the large-occupation and continuum limits. Changing the count also changes the microscopic family, and the older area readout ties it to other parameters. This comparison supplies no automatic way to realize the required inertia.

## 8 · Reproduction and limits

The [executable checks](scripts/moving_marker_quanta.py) use the project's real oscillator overlaps. The data contain several independent checks.

* The real Gaussian integration error across 1,035 settings was below $1.1\times10^{-15}$. The Cartesian Hermite check used the coefficients $(\sqrt6/4,1/2,\sqrt6/4)$ at $(4,0),(2,2),(0,4)$. The direct difference stencil and integrated row give separate tests of (1).
* The phase tests used all 64 input columns with each circular occupation from zero to seven, with a buffer through level eleven on each axis. For the vacuum-to-four entry, the fourfold result was $-0.5$ to roundoff. The threefold residual was below $1.2\times10^{-16}$. A separate real-time check of the isolated neutral difference form on 80 radial states gave $P_{2,2}/t^2=0.2499906$ at $t=0.003125$ with $\kappa=1$.
* For the magnetic kinetic operator without the bounded potential, order 16 in each Dirichlet direction gave lowest variational energies 26.2607, 48.1250 and 84.0006 at charges 48, 96 and 168. Their rigorous lower bounds are 24, 48 and 84.
* The coupled small-ring control uses three sites, $J=0.46$, at most two quanta in each polarization across the ring and two or three sine functions per shape coordinate. For both generators, both cutoffs, two mobilities and three twists, all 24 truncated traces lay between a product Gibbs lower estimate and a Golden–Thompson upper estimate. At order three, $\kappa=0.075,\theta=0$, the normalized parallel values were 0.999619, **0.999794**, 0.999811. The three-phase values were 0.932432, **0.933276**, 0.933364. The bold numbers are direct diagonalizations within those cuts.
* The 514-site upper bound uses the complete frozen Bose spectrum and (5)–(6). The integration checks in the data evaluate analytic comparison functions. Neither calculation diagonalizes a 514-site interacting shape and matter system.

### What is checked in Lean

| Module | Statements | Scope |
|---|---:|---|
| [MarkerFourQuanta](UnifiedTheory/Audit/MarkerFourQuanta.lean) | [9](scripts/CheckMarkerFourQuanta.lean) | Radial moments, time-step reduction, continuum coefficient, shear identity and charge selection |
| [ShearClockAverage](UnifiedTheory/Audit/ShearClockAverage.lean) | [9](scripts/CheckShearClockAverage.lean) | Ordered shear-square algebra, third and fourth roots, diagonal bounds and neutral difference form |
| [MobileContact](UnifiedTheory/Audit/MobileContact.lean) | [9](scripts/CheckMobileContact.lean) | Charge distribution factors, shifted resolvent algebra, conditional variance cost and thermal comparisons |
| [MarkerFluxScale](UnifiedTheory/Audit/MarkerFluxScale.lean) | [8](scripts/CheckMarkerFluxScale.lean) | Moment implications, normalized ratio, divergence and false-positive limit given the indicated bounds |

These 35 declarations were checked with Lean 4.28.0, warnings as errors and standard axioms only. The operator expansions, heat and entropy inequalities, Gaussian integrals, spectral arguments and their application to the full thermal system are written mathematics. The Lean scale statements start from explicit scalar hypotheses. They do not establish the operator inequalities themselves.

### Decision for UnifiedTheory

1. An unfiltered laboratory register on the moving geometry gives a nonzero transition. Number conservation needs a physical mechanism.
2. Forming kinetic energy after frame transport avoids a cost left by averaging the Hamiltonian. Only the former survives the $\kappa=x^{3/2}$ comparison.
3. Both tested constructions fail at fixed mobility for this one independently moving, curvature-carrying shape. This does not exclude rigid collective geometry, correlated constraints, counterterms or other microscopic dynamics. The result is specific to the stated model and graph.
4. The next decisive quantity is the shape inertia in the very same clock units as the electromagnetic transfer. The earlier fixed-copy transfer and the growing-copy continuum family are distinct. A derivation must determine whether the effective mobility actually falls faster than $x/L$ or whether correlated shape motion avoids the local charge cost. No observed coupling, dynamical gravitational completion or experiment is claimed here.
