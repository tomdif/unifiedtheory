# Sharp partial null focusing in the free radiative vacuum

Consider one real harmonic and one polarization, a frozen spherical corner, affine interval \(\epsilon\le t\le1\) with \(0<\epsilon<1\), and the positive-frequency Fock vacuum of the full-interval focusing Hamiltonian. At every fixed \(\epsilon<v<1\), its vacuum-normal-ordered partial focusing has expectations tending to \(-\infty\) on unit vectors supported on **zero and two particles only**. The particles occupy genuine continuum modes. This answers the sharp-partial-operator lower-bound question in Proposition 3 of the linked critique under its stated free-field assumptions. No estimate for the integrated exponential clock follows from these negative first moments. [Baraiya, proof at pinned revision](https://github.com/vixhal-baraiya/null-clock-obstruction/blob/58befb71e99947f95b0adb8938354acfbcadc151/PROOF.md) · [Chandrasekaran, original preprint](https://arxiv.org/abs/2611.34924v1)

## Full-interval modes

Set \(u=t^2/2,\ a=\epsilon^2/2,\ b=1/2,\ L=b-a,\ w=v^2/2\). With \(x=th\), \(D=\partial_u-V(u)\), \(V=1/(2u)\), direct change of variables gives
\[
 Q_v=\tfrac14\int_a^w (Dx)^2du,\qquad
 \Omega(x,z)=\kappa\int_a^b(x'z-z'x)du,\qquad x(a)=x(b)=0 .
\]
Let \(y_n\) be the real normalized Dirichlet eigenfunctions of \(D^*D=-\partial_u^2-1/(4u^2)\) with \(y_n'(a)>0\) and eigenvalues \(k_n^2\). All \(k_n>0\), since \(Dx=0\) has no nonzero solution vanishing at \(a\). The following are the positive-frequency wave functions with a choice of the oscillator phase:
\[
 x_n=c_ne^{-ik_n(u-a)}y_n,\qquad c_n=\sqrt{\frac{\hbar}{2\kappa k_n}}.
\]
Indeed \(D^*Dx_n=2ik_n x_n'\). Integration by parts gives the generalized Hamiltonian eigenvalue \(k_n/(2\kappa)\) and \(\Omega(\bar x_n,x_n)=i\hbar\). Skewness of \(\Omega\) and symmetry of the energy form give orthogonality for unequal signed frequencies. For completeness, the Riesz representative of \(\Omega\) in the energy norm \(\|Dx\|_2\) on \(H_0^1(a,b)\) is compact and skew-adjoint by the compact embedding into \(L^2\) and integration by parts. Its kernel vanishes because vanishing pairing forces \(x'=0\). Its eigenvectors span that energy space. Gauge transformation by \(e^{ik(u-a)}\) reduces their eigenproblem to the Dirichlet problem above. This establishes the full oscillator expansion. The phase convention for positive versus negative complex time changes phases of pair coefficients and leaves all energies below unchanged.

Putting \(f_n=Dx_n\), define
\[
 A_{nm}(w)=\tfrac12\int_a^w\bar f_n f_m\,du,\qquad
 B_{nm}(w)=\tfrac14\int_a^w f_nf_m\,du .
\]
These are the number and annihilating-pair coefficients of the Wick form. In particular \(A_{nm}(b)=\hbar k_n\delta_{nm}/(2\kappa)\) and \(B_{nm}(b)=0\). There is an exact single-mode partial coefficient
\[
 B_{nn}(w)=\frac{\hbar}{8\kappa k_n}e^{-2ik_n(w-a)}
                y_n(w)\,[y_n'(w)-V(w)y_n(w)] .
\]
To verify it differentiate \(e^{-2ik_n(u-a)}y_n(y_n'-Vy_n)\) and use the Dirichlet equation. The lower-end boundary term vanishes.

## Two particles at a sharp cut

Let \(g_N=N^{-1/2}\sum_{n=N}^{2N-1} f_n\) be the shear amplitude of one normalized superposition of modes, and \(0<s=w-a<L\). The bounded smooth potential on \([a,b]\) gives
\[
 g_N(a+z)=C\sum_{n=N}^{2N-1}\sqrt{n/N}\,e^{-2\pi i n z/L}+O(1),
 \qquad C^2=\hbar\pi/(\kappa L^2),
\]
uniformly on \(0\le z\le L\). For detail, comparison to the free Dirichlet Laplacian by the minimax principle gives \(k_n=n\pi/L+O(1/n)\). The initial-value integral equation
\[
 y_n(a+z)=h_n\sin(k_nz)+k_n^{-1}\int_0^z
    \sin(k_n(z-r))\,[-1/(4(a+r)^2)]\,y_n(a+r)\,dr
\]
first gives uniform error \(O(|h_n|/k_n)\) by the integral inequality for its sup norm. Normalization then yields \(h_n=y_n'(a)/k_n=\sqrt{2/L}+O(1/n)\). Differentiation gives \(y_n'=k_nh_n\cos(k_nz)+O(1)\) uniformly. Each normalized \(f_n\) therefore differs from \(C\sqrt n\, e^{-2\pi i nz/L}\) by \(O(1/\sqrt n)\), which gives the displayed bound on \(g_N\).

Write \(A=\frac12\int_0^s|g_N|^2\,dz\), \(B=\frac14\int_0^s g_N^2\,dz\), translating its argument by \(a\). The \(O(1)\) profile error contributes \(O(\sqrt N)\) to each integral by Parseval and Cauchy–Schwarz. The leading trigonometric polynomial has intensity symmetric about \(L/2\). Summation by parts bounds it uniformly on closed interior subintervals, because its coefficients \(\sqrt{n/N}\) are monotone and bounded. Its full integrated squared norm divided by \(N\) tends to \(3LC^2/2\), so each fixed interior cut retains half of this leading energy. Thus
\[
 \lim_{N\to\infty} A/N=\frac{3\pi\hbar}{8\kappa L}.
\]
For \(B\), direct integration of the squared leading polynomial gives
\[
 B=\frac{\hbar}{8i\kappa L N}\sum_{N\le n,m<2N}
      \frac{\sqrt{nm}}{n+m}\big(1-e^{-2\pi i(n+m)s/L}\big)+O(\sqrt N).
\]
The sum with the exponential is \(O_s(N)\). For each \(m\), the weights as a function of \(n\) have uniformly bounded variation and the exponential has bounded partial sums. The remaining double sum divided by \(N^2\) is a Riemann sum for \(I=\int_1^2\int_1^2\sqrt{xy}/(x+y)\,dx\,dy=0.4952078974\ldots\). Consequently \(|B|/N\to\hbar I/(8\kappa L)>0\).

In the vacuum and normalized two-particle excitation of this superposition, the matrix of the Wick form has diagonal \(0,2A\) and off-diagonal modulus \(\sqrt2|B|\). All spectator modes are in their vacuum. Its smaller eigenvalue \(E_N=A-\sqrt{A^2+2|B|^2}\) therefore satisfies
\[
 \boxed{\displaystyle\lim_{N\to\infty}E_N/N=
 \frac{\hbar}{8\kappa L}\left(3\pi-\sqrt{9\pi^2+2I^2}\right)<0.}
\]
This gives a rate for an explicit trial sequence. Each state has excitation energy of order at most \(N\); the conclusion is about a state-independent lower bound. At the endpoint \(w=b\) the pair coefficient vanishes exactly.

The [Bessel-mode check](scripts/tensor_null_clock_sharp_cut.py) uses the exact radial basis proportional to \(\sqrt u[J_0(k_na)Y_0(k_nu)-Y_0(k_na)J_0(k_nu)]\). It checks the symplectic normalization, full number and pair matrices, the partial diagonal primitive and the trial energies independently of the original Galerkin script.

## A finite endpoint noise budget bounds phase sensitivity

Consider any positive partial focusing form $T_v$ on this Fock space
which obeys $0\le T_v\le H+C I$, where $H=\sum_n E_n N_n$ is the
normal-ordered endpoint and $C\ge0$ is a finite noise allowance. No
locality, Wick prescription, or polynomial dependence on the fields is
needed. Let $g$ be a normalized finite one-particle packet,
$e_g=\langle g,Hg\rangle$, and $|2_g\rangle$ its normalized two-particle
state. Define $B_T(g)=\langle\Omega,T_v\,2_g\rangle/\sqrt2$ by the form.
It is precisely the coefficient of $z^2$ at quadratic order in the
expectation on a coherent displacement of amplitude $zg$. Indeed the
coherent vector starts as $e^{-|z|^2/2}(\Omega+z|1_g\rangle+
z^2|2_g\rangle/\sqrt2+\cdots)$. Its series converges in endpoint form
norm on bounded $z$ for every such packet.

Compress both sides of the order inequality to $\Omega,|2_g\rangle$.
The upper matrix is $K=\operatorname{diag}(C,C+2e_g)$. For $C>0$ the
compression of $T_v$ conjugated by $K^{-1/2}$ is a positive contraction.
Its off-diagonal modulus is at most $1/2$, since subtracting half the
identity gives norm at most $1/2$. For $C=0$ positivity kills the
vacuum row directly. This proves

$$
 |B_T(g)|\le\sqrt{C(C+2e_g)/8}.
$$

For the coherent band $g_N$ above, $e_{g_N}/N\to
3\pi\hbar/(4\kappa L)$ and $|B_{\rm classical}(g_N)|/N\to
\hbar I/(8\kappa L)>0$. Hence every fixed endpoint noise allowance
forces the ratio of the allowed quantum phase response to the classical
one to tend to zero, at least as fast as $N^{-1/2}$. To recover even a
fraction $\delta>0$ of the classical response at that band requires

$$
C\ \ge\ \sqrt{e_{g_N}^2+8\delta^2 |B_{\rm classical}(g_N)|^2}
             -e_{g_N} .
$$

This lower bound grows linearly with $N$ at fixed $\hbar,\kappa,L$.
The coefficient being tested is the phase-dependent **weak-probe**
response at the vacuum. Classical convergence at large occupation of
each fixed mode, proved below for the registered detector, takes a
different limit. The bound specifies which response a finite-noise
microscopic clock must change if it retains the endpoint inequality.

### The optimal noise scale for all cuts and all weak waves

Retain endpoint modes $1,\ldots,M$ at fixed $\epsilon>0$. Write $H$
for their number Hamiltonian with arbitrary occupation and let $C_M$
be the infimum of the $C$ for which an increasing family of positive
forms $T(w)$ has $T(a)=0$, $T(b)=H+CI$, and reproduces the **quadratic
Taylor coefficients** of the classical partial focusing on every
coherent displacement at every cut. The vacuum baseline may depend
on $w$. Couplings to sectors containing three or more particles are
unrestricted. Then, with constants depending on the fixed geometry,

$$
                     C_M=\Theta\big((\hbar/\kappa) M^{3/2}\big).
$$

**Lower bound.** Put $N=\lfloor M/2\rfloor$ and center $N$ disjoint
windows at $u_j=a+(j+1/2)L/N$, $j=0,\ldots,N-1$, with common
half-width $h=L/(64N)$. For the $j$th test use a normalized coherent
packet with coefficients $N^{-1/2}e^{2\pi in(u_j-a)/L}$ on
$N\le n<2N$. These packets all have the same one-particle energy
$e=O((\hbar/\kappa)N)$. Let $F_j$ be the resulting shear on its
window. The uniform mode estimate in the sharp-cut calculation is
$f_n(a+z)=C_0\sqrt n\,e^{-2\pi inz/L}+O(n^{-1/2})$ at fixed
$\hbar/\kappa$, with $C_0>0$. Each leading summand in $F_j$ has
argument of magnitude at most $\pi/16$ throughout the window.
The leading sum has magnitude bounded below by a constant times $N$;
the absolute sum of the errors is $O(1)$. Consequently
$\operatorname{Re}(F_j^2)\ge c N^2$ there for all sufficiently large
$N$, uniformly in $j$. Restoring normalization, the anomalous
coefficient $B_j=\frac14\int_{u_j-h}^{u_j+h} F_j^2du$ has
$|B_j|\ge b_0(\hbar/\kappa)N$ with $b_0>0$.

Let $T_j$ denote the positive increment on this window and
$c_j=\langle\Omega,T_j\Omega\rangle$. Disjointness gives
$\sum_j c_j\le C$. For the corresponding two-particle state,
$|\langle\Omega,T_j2_{g_j}\rangle|^2=2|B_j|^2\le c_j(C+2e)$.
Summation gives $2\sum_j|B_j|^2\le C(C+2e)$, proving the stated
lower scale. Requiring a fixed positive fraction of each window's
phase signal yields the same exponent.

An independent lower bound uses one two-particle state. Take an equal
normalized sum $\chi$ of distinct unordered pairs $(m,3N-m)$ with
$N<m<3N/2$. Its mean energy is $O((\hbar/\kappa)N)$. Polarizing the
quadratic coherent response fixes the vacuum-to-$\chi$ density to a
constant times the normalized sum of $f_m f_{3N-m}$. The common leading
phase is $e^{-6\pi i N(u-a)/L}$, each leading amplitude is of order
$(\hbar/\kappa)N$, and each product has uniform error $O(\hbar/\kappa)$.
The integral $J_\chi$ of the absolute value of this density is therefore
of order $(\hbar/\kappa)N^{3/2}$. Positivity on every increment gives
$J_\chi^2\le C(C+\langle\chi,H\chi\rangle)$ by Cauchy–Schwarz over
partitions. This exhibits the mode-pair coherence responsible for the
lower bound even though $\chi$ contains just two quanta.

**Matching construction.** Decompose Fock space into the vacuum,
one-particle space, two-particle space and higher sectors. Let $A(u)$
be the positive matrix with entries $\bar f_n f_m/2$. Define the
two-particle column $b(u)$ by its overlap
$\langle b(u),2_g\rangle=(\sum g_n f_n)^2/(2\sqrt2)$ for unit $g$.
Thus the bra $b(u)^*$ is the classical pair response in the vacuum
row of the operator density. Endpoint orthogonality gives
$\int b=0$ and $\int A=H_1$. With $L=b-a$ as above, set
$K_2=\int b(u)b(u)^*du$ on the two-particle space. Here and below
$H_m$ denotes the restriction of $H$ to the indicated sector.

To bound $\|K_2\|$, identify a unit pair vector with a symmetric
matrix $v$ of Hilbert–Schmidt norm one. The tested integrand is a
constant multiple of $|\sum_{ij}v_{ij} f_i f_j|^2$. Cauchy–Schwarz
in $i$ bounds its integral by

$$
\left(\sup_u\sum_i |f_i(u)|^2\right)
       \int_a^b\sum_i\Big|\sum_j v_{ij} f_j(u)\Big|^2du .
$$

The first factor is $O((\hbar/\kappa)M^2)$ from the uniform mode
bound and the second is at most $2E_M$ by endpoint orthogonality.
Hence $\|K_2\|=O((\hbar/\kappa)^2 M^3)$. Take
$C=\sqrt{L\|K_2\|}$ and $p=C/L$. Use the following density on the
vacuum plus two-particle block:

$$
\begin{pmatrix}p&b(u)^*\\ b(u)&b(u)b(u)^*/p\end{pmatrix}
{}+\begin{pmatrix}0&0\\0&(H_2+CI-K_2/p)/L\end{pmatrix}.
$$

Both summands are positive. On the one-particle block take $pI+A(u)$,
and on all higher sectors take $(H_{\ge3}+CI)/L$, with no other
off-diagonals. Integrating these forms gives the required positive
increments and exactly $H+CI$ at the endpoint. The coherent-state
normalization subtracts the vacuum baseline from the one-particle
coefficient, leaving precisely $A(u)$. The vacuum-to-pair row gives
the prescribed phase coefficient. This proves the upper bound for
all packets and all cuts at once. The construction is an optimization
over detectors at finite cutoff. Exact operator equality to the
classical square at arbitrary occupation and implementation by a
local gravitational Hamiltonian impose further requirements.

For comparison, even one packet gives a sharp elementary obstruction
when all cuts are sampled. For any partition, positivity and
Cauchy–Schwarz give
$\sum |\Delta B_T|\le\sqrt{C(C+2e_g)/2}$. The classical total
variation of $B_{\rm classical}(w)=\frac14\int_a^w f_g^2$ is
$e_g/2$. Thus resolving its full variation requires
$C\ge(\sqrt{3/2}-1)e_g$. The stronger exponent above arises when
different packets are tested in disjoint windows against the same
vacuum noise budget.

### Matching through fourth order restores the quadratic ultraviolet cost

Strengthen the same detector specification by requiring the classical
coherent expansion through degree four. The classical target is
quadratic, so in particular its quartic Taylor coefficients vanish.
Now the minimum endpoint allowance is exactly

$$
  C_M^{(4)}=(\sqrt{3/2}-1)\sum_{n=1}^M E_n .
$$

This scales as $(\hbar/\kappa)M^2$. The ordinary positive raw square
reproduces the response at every amplitude with the larger endpoint
constant $\tfrac12\sum E_n$.

For the lower bound denote the vacuum baseline measure by $d\nu$;
its total is $C$. On any interval probe a unit mode combination $g$
by coherent amplitudes $z g$, and average over the phase of $z$.
For the interval increment $T_J$ set
$t_j=\langle j_g,T_J j_g\rangle$, with $0_g=\Omega$. The phase average
through order four in $|z|$ is

$$
t_0+(t_1-t_0)|z|^2+\tfrac12(t_2-2t_1+t_0)|z|^4+O(|z|^6).
$$

The classical match fixes $t_2=t_0+\int_J|f_g(u)|^2du$
with $f_g=\sum g_n f_n$. The phase-dependent quadratic coefficient also
fixes $\langle\Omega,T_J2_g\rangle=\int_J f_g^2du/(2\sqrt2)$.
Compress the positive measure to $\Omega,|2_g\rangle$ and take its
Lebesgue density. Finite-dimensionality of the two-particle space
allows taking it on one full-measure set for every $g$, by polarization
or by a countable dense set. The singular part of $d\nu$ contributes
only additional endpoint cost. Writing $p=d\nu_{\rm ac}/du$ gives

$$
p(u)\big[p(u)+|f_g(u)|^2\big]\ge |f_g(u)|^4/8 .
$$

Choose $g$ proportional to $\overline{(f_n(u))}_{n=1}^M$ at each $u$.
Then $p(u)\ge(\sqrt{3/2}-1)\sum_n|f_n(u)|^2/2$. Integration gives
the lower bound. Only the phase-averaged quartic coefficient in each
input direction is used.

**Attainment.** Set $s=\sum_n |f_n(u)|^2$ and
$c=(\sqrt{3/2}-1)/2$. If $s>0$, let $a_e=s^{-1/2}\sum f_n(u)a_n$
be the normalized instantaneous oscillator, $N_e=a_e^\dagger a_e$.
Let $P$ project onto total occupations at most three, independently of
$u$. Take the density

$$
 s\left[cI+\tfrac12 N_e+
             \tfrac14 P(a_e^2+a_e^{\dagger 2})P\right].
$$

At $s=0$ use the zero density. Outside $P$ it is positive. Inside
$P$ fix the occupation of the orthogonal spectator modes. The active
oscillator then has at most three quanta. In the even block $0,2$ the
diagonals divided by $s$ are $c,c+1$ with off-diagonal $\sqrt2/4$.
Here $c(c+1)=1/8$, so the block is positive with a zero eigenvalue.
In the odd block $1,3$ the diagonals are $c+1/2,c+3/2$ with
off-diagonal $\sqrt6/4$, giving a strictly positive determinant.
Shorter chains are principal submatrices. Integrating eliminates the
pair terms by $\int f_n f_m=0$, leaving $H+2c\sum E_n I$. Projection
of the pair terms first removes transitions between total occupations
two and four. Their coherent matrix elements have degree six. The
whole coherent Taylor expansion through degree four therefore agrees
with the classical square plus baseline. In fact all degree-five
coefficients vanish by parity. The lower bound is attained at every
finite cutoff, with no input from graviton self-interactions.

For this explicit optimizer the coherent phase signal at arbitrary
amplitude is the classical pair signal multiplied by
$e^{-\mu}(1+\mu)$, where $\mu=\sum|z_n|^2$. An annihilating pair
can end only in total occupations zero and one after compression.
Their Poisson probabilities give this factor. This quantifies the
sixth-order term the optimizer is free to change. At fixed
$\epsilon,\kappa,L$, retaining all these fourth-order responses with
vanishing vacuum baseline in a simultaneous classical and continuum
limit is possible precisely when $\hbar M^2\to0$. At fixed nonzero
$\hbar$ the optimal baseline diverges. [Finite-mode checks](scripts/tensor_null_clock_sharp_cut.py)

**Implication for the actual clock exponential.** The fourth-order
lower bound is local in $u$. For any qualifying positive-increment
detector and any fixed $a<w_0<b$, its vacuum mean partial focusing
at $w\ge w_0$ is at least $c\int_a^{w_0}s(u)du$. The uniform
mode asymptotic gives $|f_n(u)|^2=C_0^2 n+O(1)$, so this mean grows
quadratically with $M$ at fixed $\hbar,\kappa$. Scalar spectral Jensen
then gives exponential growth in $M^2$ for the vacuum mean of the
integrated clock on any fixed patch of positive angular measure with
$\lambda\ge\lambda_0>0$ independently of the cutoff. This conclusion
controls a mean. Small probabilities at bounded readings require a
spectral estimate.

For the explicit optimizer above there is also a spectral estimate.
On Fock space with projection to at most three particles the norm of
the pair annihilation operator with a symmetric coefficient matrix
$B$ is bounded by $\sqrt6\|B\|_{\rm HS}$, by Cauchy–Schwarz or
contraction of two indices. To estimate the pair matrix exactly,
integrate by parts in $D^*D x_n=2ik_n x_n'$, in turn for $n$ and
$m$. Weighting these two identities by $k_m,k_n$ gives

$$
\int_a^w f_n f_m\,du =
\frac{k_m f_n x_m+k_n x_n f_m+2ik_n k_m x_n x_m}{k_n+k_m}(w).
$$

The endpoint mode estimates $|x_n|=O(\sqrt{\hbar/(\kappa k_n)})$
and $|f_n|=O(\sqrt{\hbar k_n/\kappa})$ bound the right side uniformly
by a constant times $(\hbar/\kappa)\sqrt{k_nk_m}/(k_n+k_m)$.
Thus the Hilbert–Schmidt norm of the $M$-mode pair matrix is
$O((\hbar/\kappa)M)$ uniformly over cuts. The number term is positive.
Uniformly for $w\ge w_0$
the partial detector therefore has a state-independent floor
$c\int_a^{w_0}s(u)du-O((\hbar/\kappa)M)$. Every fixed integrated
clock cap is empty for sufficiently large $M$ for this particular
optimizer.

**The same optimal noise permits any low-clock rank.** Keep the
optimizer on total occupations zero through three. Its subspace is
invariant. In higher sectors choose a subset $\mathcal S$ of number
states, of any specified finite cardinality or countably infinite
cardinality. The states may all occupy only the first mode and thus
persist under refinement. Give each number state an independent
increasing diagonal partial reading with endpoint $K=H_m+C$. On
unselected states take $K(v-\epsilon)/(1-\epsilon)$. On selected states
take a smooth ramp from zero to $K$, confined to the final affine
interval of width

$$
\delta_K=\tfrac12(1-\epsilon)e^{-2\lambda_{\max}K}.
$$

All increments are positive, the endpoint is unchanged, and these
choices first affect coherent diagonal terms at degree eight. No
couplings to higher sectors are needed for the quartic optimum. The
excess integrated clock reading of a selected state above the
shear-free baseline $R(1-\epsilon)$ is at most
$R\delta_K e^{\lambda_{\max}K}$, uniformly tending to zero since
$K\ge C\to\infty$. On unselected states a fixed late interval and
fixed positive angular patch give a uniform exponentially growing
floor. The optimizer's spectral estimate already gives such a floor
on total occupations at most three. Thus for every fixed cap strictly
above the shear-free reading, the accepted rank for all sufficiently
large $M$ is exactly $|\mathcal S|$. This is an explicit
underdetermination result, including at minimum endpoint noise. The
late ramps are chosen by the detector designer. Microscopic dynamics
would have to select the actual higher-sector response.

The endpoint calibration and coherent-response tests are assumptions
of this detector problem. Chandrasekaran chooses a family of Gaussian
incoming states and asks for positive spectral weight at bounded
clock readings. The preprint does not derive this calibration or
require that its Gaussian minimize the focusing. Its oscillator count
in Appendix D.3 uses a different quadratic form. [Incoming states](https://arxiv.org/html/2611.34924v1#S4.SS2)
· [Diamond projection](https://arxiv.org/html/2611.34924v1#S5.SS1)
· [Oscillator count](https://arxiv.org/html/2611.34924v1#A4.SS3)

### All coherent orders and the bare clock in the exact radial cutoff

At finite $M$, matching **every** coherent Taylor coefficient on every
prefix determines the focusing form up to its scalar vacuum baseline.
Indeed $T(w)\le H+CI$ bounds its occupation matrix elements by
Cauchy–Schwarz, so the coherent symbol times $e^{\|z\|^2}$ is an
absolutely convergent series in $z,\bar z$ on every bounded set.
Each coefficient is a number-basis matrix element divided by the
corresponding factorial factors. Thus $T(w)$ equals the ordinary Wick
square integrated to $w$, plus the baseline. For positive increments
the Lebesgue density of the baseline must be at least $s(u)/4$.
To see this, at almost every $u$ test the density on a countable dense
set in each finite occupation sector. This gives positivity of the
shifted instantaneous Wick square on *all* finite-particle vectors.
In the active oscillator that square is
$s[(a_e+a_e^\dagger)^2-1]/4$. There are unit vectors with quadrature
variance arbitrarily close to zero, approximable by finite Hermite
expansions in oscillator form norm. The stated floor follows.
Consequently the exact minimum endpoint allowance at all orders is
$\tfrac12\sum E_n$. At that minimum the entire baseline equals the
raw one and the family of operators is unique.

For this bare operator one can also determine its **spectral bottom
on the entire Fock space** to relative precision $O(1/M)$ at each
fixed interior cut. In fact uniformly in $w\in[a,b]$,

$$
0\le\langle\Omega,Q_{w,\rm raw}\Omega\rangle-
       \inf\operatorname{spec} Q_{w,\rm raw}
       \le C_* (\hbar/\kappa)M .
$$

Let $F:\mathbb C^M\to L^2[a,w]$ have columns $f_n$, and let
$S=FF^\dagger$. The linear shear field has commutator kernel
$K=S-\bar S$. For any finite-particle unit state its two-point kernel
$V(u,u')=\langle L(u)L(u')\rangle$ is positive, with $V-\bar V=K$.
The trace triangle inequality gives
$\langle Q_{w,\rm raw}\rangle=\operatorname{Tr}V/4\ge\|K\|_1/8$.
The Powers–Størmer inequality on positive matrices gives

$$
\|S-\bar S\|_1\ge
\|\sqrt S-\sqrt{\bar S}\|_2^2
\ge 2\operatorname{Tr}S-2\|F^\dagger\bar F\|_1 .
$$

All operators here have finite-dimensional joint range, and the last
step uses polar decomposition of $F,\bar F$. For the first inequality
set $X=\sqrt S$, $Y=\sqrt{\bar S}$, $D=X-Y$. Testing $X^2-Y^2=XD+DY$
against $\operatorname{sign}D$ gives $\operatorname{Tr}|D|(X+Y)$.
In an eigenbasis of $D$, the diagonal of $X+Y$ dominates that of
$|D|$ since $X,Y$ are positive. This proves the inequality directly.
Thus the largest
possible reduction below the vacuum value $\operatorname{Tr}S/4$
is at most $\|F^\dagger\bar F\|_1/4$. Finite number vectors form a
core for these finite-mode shear-square forms, so the estimate holds
on their full form domains.

The prefix identity above gives a stronger bound than entrywise
summation. Write $a_n=f_n(w)/\sqrt{k_n}$, $b_n=\sqrt{k_n}x_n(w)$.
The unconjugated pair Gram matrix is the sum of three terms with
entries $G_{nm}(a_n b_m+b_n a_m+2i b_n b_m)$, where

$$
G_{nm}=\frac{\sqrt{k_n k_m}}{k_n+k_m}
=\int_0^\infty\sqrt{k_n k_m}e^{-(k_n+k_m)t}\,dt .
$$

This matrix is positive with trace $M/2$. The three terms are products
of $G$ and diagonal multipliers with norms $O(\sqrt{\hbar/\kappa})$
on each side, uniformly in the cut. Hence
$\|F^\dagger\bar F\|_1=O((\hbar/\kappa)M)$. Combining the result
with $|f_n(u)|^2=(\hbar\pi/(\kappa L^2))n+O(\hbar/\kappa)$ gives

$$
 \inf\operatorname{spec} Q_{w,\rm raw}
  =\frac{\hbar\pi(w-a)}{8\kappa L^2}\,M^2+O((\hbar/\kappa)M).
$$

For any fixed late interval and angular patch of positive weight,
the integrated raw clock therefore exceeds every fixed cap on
**every** state for sufficiently large $M$. This argument uses
the actual full-interval Dirichlet frequencies and includes all
occupations of those modes. It does not require monotonicity between
cutoffs on changing Hilbert spaces.

## The integrated exponential after vacuum subtraction

The positive and negative fluctuations have different consequences for
the clock. In the same continuum-mode regulator, subtracting the vacuum
mean of each partial square *before exponentiating* still gives a
diverging integrated clock expectation in the full-interval vacuum.

At cutoff $K$ let $W=:\!Q_{v,K}\!:$ and write
$W=P^\dagger+d\Gamma(A)+P$, where $P^\dagger$ creates two quanta.
The matrix $A$ is a positive Gram matrix even at a partial cut. Thus
$W\Omega=P^\dagger\Omega$, $\langle W\rangle_\Omega=0$, and

$$
 \langle W^3\rangle_\Omega
 =\langle P^\dagger\Omega,d\Gamma(A)P^\dagger\Omega\rangle\ge0 .
$$

For every real $x$, the Taylor polynomial through degree three is a
lower bound for $e^x$ by the positive fourth-order remainder. Apply
this scalar inequality to the spectral measure of $W$ in the vacuum.
For any $\lambda\ge0$,

$$
 \langle e^{\lambda W}\rangle_\Omega
 \ \ge\ 1+\tfrac12\lambda^2\|P^\dagger\Omega\|^2
 \ \ge\ 1+\lambda^2|B|^2 .
$$

The second inequality uses the normalized two-particle wave packet
above. All polynomial moments exist at finite mode cutoff. The left
side is an extended nonnegative expectation, so the inequality also
applies when the vacuum has already left its exponential form domain.
Take $N=\lfloor(K+1)/2\rfloor$ and use the band from $N$ to $2N-1$.
At every fixed interior cut,

$$
 \liminf_{K\to\infty} K^{-2}\langle e^{\lambda W}\rangle_\Omega
 \ \ge\ \frac{\lambda^2}{4}
           \left(\frac{\hbar I}{8\kappa L}\right)^2 .
$$

For a real angular harmonic the local angular multiplier $\lambda(y)$
is proportional to its squared magnitude and is positive on a set of
positive area. Integrating in the original radial variable $v$ and in
angle, Fatou's lemma gives a positive lower bound on the integrated
clock expectation divided by $K^2$. The endpoints have zero measure.
This estimates a different observable from an exponential with its own
renormalization. It establishes failure of a finite vacuum first moment
under this clock prescription. A normalized state may have both an
infinite mean and nonzero probability of a finite reading; the rank
of the Wick-clock diamond projection remains unresolved.
[Vacuum moment calculation](scripts/tensor_null_clock_sharp_cut.py)

## A phase-averaged clock with a finite nonempty projection

A comparison clock solves the spectral problem exactly for the same
single harmonic and fixed corner. It also identifies an observable
that would have to change. Evolve the Wick-ordered partial quadratic
with the *full-interval* oscillator Hamiltonian and average its
Heisenberg evolution over arbitrarily long times **before** taking the
exponential. The time here labels the unitary generated by the endpoint
quadratic. Identifying that evolution with a physical measuring process
is an additional assumption.

On the finite-mode finite-particle domain the Cesàro average at every
finite cutoff is elementary. The Dirichlet frequencies are positive
and distinct, so each pair term and each off-diagonal number term
averages to zero. Taking the cutoff to infinity in the diagonal forms gives

$$
 Q_v^{\rm av}=\sum_{n\ge1} a_n(v)N_n,\qquad
 a_n(v)=\tfrac12\int_a^{v^2/2}|f_n(u)|^2du,\qquad
 E_n=a_n(1)=\hbar k_n/(2\kappa).
$$

These operators are positive, have monotone increments, annihilate the
vacuum, and exactly reproduce the excitation energy at the final cut.
Fix $\epsilon<v_0<1$. The uniform mode asymptotic used above implies
$a_n(v_0)/E_n\longrightarrow (v_0^2/2-a)/L>0$. Each individual ratio
is positive by uniqueness of the radial differential equation. Thus
$c_0=\inf_n a_n(v_0)/E_n>0$. Select an angular set of normalized area
$p>0$ on which the harmonic's squared sampling weight obeys
$\lambda(y)\ge\lambda_0>0$. For corner radius $R$, the clock reading
on each number configuration $\boldsymbol m$ then satisfies

$$
 U^{\rm av}(\boldsymbol m)\ \ge\
 R p(1-v_0)\exp\!\left(\lambda_0 c_0\sum_n E_n m_n\right).
$$

Every configuration below a finite reading consequently has bounded
total oscillator energy. Since $E_1>0$ and $E_n\to\infty$, there are
only finitely many such configurations. The vacuum reads exactly
$R(1-\epsilon)$ and is included whenever the cap reaches that value.
All finite-particle number basis vectors have finite clock readings;
the diagonal operator therefore has a dense domain. This gives a
nonempty finite-rank projection under a specified change of observable
with all radial modes retained.

This choice has a measurable cost. A coherent one-mode wave contributes
$2\operatorname{Re}(B_{nn}(v)\alpha_n^2)$ to the original
vacuum-subtracted partial mean in addition to $a_n(v)|\alpha_n|^2$.
Phase averaging discards the former term even in the classical limit.
It also discards interference between different radial frequencies.
Recovering this particular clock from microscopic dynamics would
therefore require an independent physical mechanism for losing those
phase records. The construction gives no state count for the nonlinear
fluctuating-corner theory.

The exact average even has a single-pointer realization with finite
timing variance in this radial model. Set $\omega_n=E_n/\hbar$.
From the Dirichlet asymptotic above, $\omega_{n+1}-\omega_n$ tends to
$\pi/(2\kappa L)>0$. The simple finite low spectrum then gives
$\Delta=\min(2\omega_1,\inf_n(\omega_{n+1}-\omega_n))>0$.
Prepare a pointer whose normalized Fourier wavefunction, in the angular
frequency variable $p$, is
$\varphi(p)=\sqrt{2/d}\cos(\pi p/d)$ on $|p|\le d/2$ and zero outside,
where $0<d<\Delta$. This is the Dirichlet ground wavefunction on that
interval. Its timing density is the modulus squared of its unitary
Fourier transform. Its characteristic function is the autocorrelation
of $\varphi$ and vanishes exactly at all frequencies of magnitude at
least $d$. The time variance is $\int|\varphi'|^2dp=\pi^2/d^2$.
Consequently compressing the controlled evolution of the Wick
quadratic against this pointer state produces precisely $Q_v^{\rm av}$
on the finite-particle domain: all nonzero frequency differences and
all pair sums lie outside the support, while the diagonal survives.
The pointer has an unbounded time coordinate with finite variance.
The compression precedes the exponential. Averaging the original
exponential defines a different measurement. The bandwidth and coupling to the full-interval
generator are specified detector properties. A uniform corner boost
alone cannot provide this frequency discrimination: its generator is
proportional to total area and acts as a scalar on a fixed-area sector.
[Corner boost, Eq. (3.43)](https://arxiv.org/html/2611.34924v1#S3)

## Coarse occupation measurements retain the classical interference

Here is an alternative single-harmonic detector on the same infinite
radial Fock space. It has a densely defined exponential clock, a nonempty
finite-rank projection at finite readings above the empty-cone reading,
and a phase-sensitive classical limit for every fixed finite-mode
coherent wave. All three properties refer to the same observable.

At each endpoint frequency measure which occupation interval contains
$N_n$: $\{0\},\{1\},[2,3],[4,7],\ldots$. This is a number measurement
that records only the leading binary digit's position. The countable
number configurations split into mutually orthogonal finite-dimensional
boxes $\mathcal B$. It is sufficient to implement the measurement at
finite cutoff by copying the interval label into an independent memory.
In the infinite Fock representation the joint spectral projections of
these number functions define it directly. Write $S$ for the occupied
frequencies in a box and $d_n$ for the lower endpoint of each interval.
Use the endpoint oscillator energies $E_n=\hbar k_n/(2\kappa)$ and set

$$
 H=\sum_n E_n N_n,\qquad E_{\mathcal B}=\sum_{n\in S}E_n d_n,\qquad
 Z_S=\tfrac12\sum_{n\in S}E_n .
$$

After recording the box, sample the ordinary positive shear square
$Q^{S}_{v,\rm raw}$ using just the occupied frequencies. It has endpoint
$H+Z_S$ on the Fock space of $S$. Calibrate each sampling amplitude
by $D_S=\sqrt{H/(H+Z_S)}$ before compression. The empty box has zero
focusing. In all other boxes the operator is the finite matrix

$$
 Q_{v,\mathcal B}=P_{\mathcal B}D_S Q^{S}_{v,\rm raw}D_S P_{\mathcal B}.
$$

It increases with $v$ in quadratic-form order, and $Q_{1,\mathcal B}$
is exactly $H$ on that box. The clock integrates the matrix exponential
of these partial readings using the original angular weight
$\lambda(y)$ and integration $R\,dv\,d\Omega/(4\pi)$. Its direct sum
is self-adjoint on the usual norm-square-summable operator domain.
Every number vector has a finite clock reading. Recording the
occupation intervals, selecting the sampled modes, and calibrating the
endpoint are detector choices. Implementing compression **before**
exponentiation is part of the observable.

**Finite rank.** The endpoint functions
$e_{n,+}=f_n/\sqrt{2E_n}$ and $e_{n,-}=\overline{e_{n,+}}$ form an
orthonormal system. Their sup norms are bounded by a common $C$ from
the uniform radial asymptotic above. For a unit box vector $\psi$, the
vector-valued shear amplitude $h_\psi(u)$ of the sampled square on
$D_S\psi$ uses $2|S|$ such functions. Parseval on their span gives
$\int_a^b\|h_\psi\|^2du=\langle H\rangle_\psi$. Cauchy–Schwarz at
each $u$ gives $\|h_\psi(u)\|^2\le2C^2|S|\langle H\rangle_\psi$.
It follows that $Q_{v,\mathcal B}\ge E_\mathcal B I/2$ whenever
$0\le b-v^2/2\le1/(4C^2|S|)$. These cuts occupy an interval of
$v$-length at least $c/(1+|S|)$ with $c>0$ uniform in the box.
On an angular region of normalized area $p>0$ with
$\lambda(y)\ge\lambda_0>0$, every clock eigenvalue in the box obeys

$$
 U_\mathcal B\ \ge\
 \frac{R p c}{1+E_\mathcal B/E_1}
             \exp(\lambda_0 E_\mathcal B/2)\,I.
$$

Here $|S|\le E_\mathcal B/E_1$. This lower bound tends to infinity.
At bounded $E_\mathcal B$ only finitely many boxes occur since
$E_n\to\infty$ and $d_n\ge1$. Every finite cap therefore has finite
rank. The vacuum reads $R(1-\epsilon)$; a sufficiently large finite
cap also includes the single-quantum box of the first mode.

**The classical clock, including its phase.** Fix finitely many
nonzero amplitudes $z_n$ and prepare coherent amplitudes
$z_n/\sqrt{\hbar}$. In this paragraph the geometric frequencies
$E_n/\hbar$ stay fixed. Let $q_{\rm cl}(v)$ be the partial integral of
the square of the corresponding real classical shear. In particular
it includes the anomalous pair terms and interference between frequencies.
For bounded angular weights, uniformly in $v,y$,

$$
 \|(e^{\lambda(y)Q_v}-e^{\lambda(y)q_{\rm cl}(v)})\psi_\hbar\|
 \longrightarrow 0 .
$$

To see this, first restrict to the finite Fock space of active
*frequencies* (with unlimited occupation). The usual unregistered
raw square there has norm error $O(\sqrt{\hbar})$ on the coherent
state relative to its classical scalar: displacing the state to the
vacuum leaves a linear field of size $O(\sqrt{\hbar})$ and a quadratic
field of size $O(\hbar)$. Each partial Gram coefficient divided by
$\hbar$ is bounded uniformly in $v$. The occupation variables are
independent Poisson variables with means $\mu_n=|z_n|^2/\hbar$.
Outside $\mu_n/2\le N_n\le2\mu_n$ for each active mode, the probability
is exponentially small. On this typical set and its two-occupation
neighborhood, the active support is the whole prescribed set and
$D_S=1+O(\hbar)$. Corrections from this normalization thus tend to
zero in norm. Each quadratic monomial changes each occupation by at
most two. Compression changes its action only within two levels of
a bin edge. Only a bounded number of dyadic edges are in each typical
window, and the maximum Poisson point mass is $O(\mu_n^{-1/2})$.
Even for an amplitude centered on an edge, the corresponding squared
norm is $O(\sqrt{\hbar})$. On the typical set, matrix entries of every
such monomial remain bounded. Finite summation and the Poisson tails
give $\|(Q_v-q_{\rm cl}(v))\psi_\hbar\|=O(\hbar^{1/4})$.

To pass to the exponential, take the union of boxes meeting the joint
typical set. Their upper endpoint energies are uniformly bounded since
each occupation increases by at most a factor of two across its box.
Scalar Lipschitz continuity of the exponential on this bounded
spectral interval gives the claimed norm estimate there. On every
remaining box $\|e^{\lambda Q_{v,\mathcal B}}\|\le
e^{2\lambda E_\mathcal B}$. The squared norm of the exceptional
contribution is bounded by a constant times
$\mathbb E[\mathbf1_{\rm atypical}\exp(4\lambda_{\max}H)]$ in the
Poisson occupation law. This tends to zero by Cauchy–Schwarz: all
fixed exponential moments of $H=\sum(E_n/\hbar)\hbar N_n$ stay
bounded. Integrating the norm estimate proves convergence of the full
clock on these coherent preparations, including vanishing variance.
The [executable check](scripts/tensor_null_clock_occupation_register.py)
computes the exponentials inside the actual boxes, compares phases,
and tests a matrix element connecting distinct radial modes.

The register uses endpoint normal modes, which are global along the
generator. Its update has not been obtained from a local null-boundary
Hamiltonian. The [continuum domain calculation](NULL_CLOCK_COHERENT_DOMAIN.md)
explains why simply leaving out a register in the earlier modewise
directed prescription can lose all finite-clock excitations.

## A detector localized before the cut has a vacuum response

Return to the exact free endpoint vacuum above with fixed $0<a<b$.
For any open interval $I$ strictly inside $(a,b)$ let $W(h)$
implement translation by a real classical profile $h\in C_c^\infty(I)$.
The vectors $W(h)\Omega$ have dense linear span in this radial Fock space.
In particular, take $I$ strictly **after** a partial reading. A bounded
positive measurement effect $M$ satisfying

$$
\langle\Omega,M\Omega\rangle=0,\qquad
\langle W(h)\Omega,M W(h)\Omega\rangle=\langle\Omega,M\Omega\rangle
\quad(h\in C_c^\infty(I,\mathbb R))
$$

is identically zero. Indeed, $M^{1/2}$ annihilates the dense set.
Only equality of the stated probabilities on displaced vacua is needed.
Commutation with the late displacements would imply that equality.
Classically, translating $x$ by such an $h$ leaves every earlier partial
focusing integral unchanged. This support condition is along one generator.

**Density for the native vacuum.** Let $c(h)$ denote the one-particle
coherent amplitude of $h$. Symplectic normalization and integration
by parts give

$$
c_n(h)=\frac{\Omega(\bar x_n,h)}{i\hbar}
      =\frac{2\kappa}{i\hbar}\int_a^b\bar x_n'(u)h(u)\,du .
$$

If $g\in\ell^2$ is orthogonal to every $c(h)$ on $I$, the distribution
$\sum_n g_n x'_n$ vanishes there. The following continuation argument
uses the exact modes, including the inverse-square potential. Write
$d_n=x_n'(a)=O(\sqrt{k_n})$, $k_n\asymp n$, and $V_0(z)=1/(4z^2)$.
On the rectangle $a\le\operatorname{Re}z\le b$,
$-s\le\operatorname{Im}z\le0$ with fixed $s>0$, the straight segment
from $a$ to $z$ avoids the pole. The mode equation
$x_n''+2ik_nx_n'+V_0x_n=0$ gives

$$
x_n(z)=\frac{d_n}{2ik_n}(1-e^{-2ik_n(z-a)})
 -\int_a^z\frac{1-e^{-2ik_n(z-t)}}{2ik_n}V_0(t)x_n(t)\,dt .
$$

The exponential in this integral has modulus at most one along each
segment. Grönwall gives $\sup |x_n|=O(k_n^{-1/2})$ and hence the
integral remainder is uniformly $O(k_n^{-3/2})$. It follows that

$$
Y_g(z)=\sum_n g_n\int_a^z
           \left(x_n(t)-\frac{d_n}{2ik_n}\right)dt
$$

is holomorphic in the open rectangle and continuous on its closure.
In fact each primitive is $O(k_n^{-3/2})$ uniformly, since the
remaining leading exponential gains a further $1/k_n$ on integration.
Uniform convergence also identifies the second distributional
derivative of its real boundary values with $\sum_n g_n x'_n$.
Thus $Y_g$ agrees with a complex affine function on $I$. Subtract it
and apply Schwarz reflection across $I$ to the continuous zero boundary
values. The identity theorem makes $Y_g$ affine throughout the rectangle,
so $\sum_n g_n x'_n=0$ on all of $(a,b)$.

Finally $C_c^\infty(a,b;\mathbb R)$ is energy-dense in the real
Dirichlet space, and $E_1\|c(h)\|^2\le Q_1(h)$.
The real and imaginary quadratures of every individual endpoint mode
lie in the Dirichlet space. Approximating them proves $g=0$. Thus the
complex span of the one-particle amplitudes supported in $I$ is dense.
To lift this to Fock space, use unnormalized exponential vectors.
Their overlap with a fixed bra at $\sum_j t_jc(h_j)$ is entire in each
$t_j$. Orthogonality for every real linear combination forces
orthogonality for complex combinations by the identity theorem in each
variable. Exponential vectors over a dense complex subspace are total.

**Explicit test of the occupation register.** In its single-quantum
box for mode $n$, the registered partial reading is exactly
$a_n(v)=\tfrac12\int_a^{v^2/2}|f_n|^2du>0$ at every interior cut.
For the bounded effect $M=I-e^{-\tau Q_v}$, $\tau>0$, projecting a
displaced vacuum on these separate boxes gives

$$
\langle W(\eta h)\Omega,M W(\eta h)\Omega\rangle
\ \ge\ \eta^2e^{-\eta^2\|c(h)\|^2}
       \sum_n |c_n(h)|^2(1-e^{-\tau a_n(v)})>0
$$

for every nonzero real $\eta$ and nonzero late pulse $h$. The vacuum
probability is zero. The register therefore responds to a pulse supported
entirely beyond the cut. The [Bessel-mode test](scripts/tensor_null_clock_occupation_register.py)
evaluates a lower bound from a finite subset, using the full classical
pulse energy to bound the omitted modes in the Poisson factor.

**Compact effects.** Every positive compact effect $M$ satisfying the
same probability invariance for late pulses vanishes even if its vacuum
probability is initially unknown. Fix one nonzero late $h$. The coherent
vectors $W(th)\Omega$ tend weakly to zero as $|t|\to\infty$: their
overlaps with finite-particle vectors are polynomials times
$e^{-t^2\|c(h)\|^2/2}$. Compactness forces the click probability on this
sequence to approach zero. Invariance fixes the vacuum probability at
zero, so the density result applies. It even suffices to impose the
probability invariance at sufficiently small real amplitudes in each
direction: the normalized coherent expectation on a real line is real
analytic, by its locally convergent exponential-vector series.
Thus a nonzero finite-rank acceptance projection at a proper cut must
respond to some later displacement of the vacuum.

There is also a vacuum-independent commutator test.
If a projection $P$ on this Fock space commutes with even one nonzero
late displacement $W(h)$, a finite-dimensional range would be invariant
under that unitary. Its restriction would have an eigenvector. On the
single oscillator along $c(h)$ the displacement is unitarily equivalent
to a nonzero translation on $L^2(\mathbb R)$; such a translation has no
normalizable eigenvector, including with spectator oscillators. Hence a
finite-rank $P$ with this exact invariance must vanish. Both statements
concern a proper **partial** cut. At the full endpoint there is no later
interval in the diamond. Dressed operators, a different vacuum
representation, and a finite nonzero vacuum response require distinct
tests in the microscopic theory.

## A fluctuating corner can prevent finite rank even after a radial repair

One continuous area fraction already matters at fixed total area. Let
$X$ denote such a fraction and suppose its spectral measure is nonatomic
on the physical sector under consideration. If the finite-reading
projection $P$ commutes with every spectral projection of $X$, then
$P$ is zero or has infinite rank. Indeed for any nonzero $\psi=P\psi$,
partition its nonatomic $X$-distribution into arbitrarily many sets of
positive mass. The spectral projections of $\psi$ onto these sets give
that many nonzero orthogonal vectors in the diamond. This proof needs
no positivity or frequency formula for the radiation, and permits
arbitrary correlations between radiation and the area fraction.

There is a test using the finite local boost itself. If $X$ has
absolutely continuous spectral measures on a nonzero finite-dimensional
diamond, every matrix element of $P e^{itX}P$ tends to zero as
$|t|\to\infty$ by the Riemann–Lebesgue lemma. Hence its operator norm
tends to zero, and $\|(1-P)e^{itX}P\|\to1$. A finite-dimensional
diamond in this regular representation must lose finite-reading support
under sufficiently large relative boosts if the same area fraction
generates those boosts. This conclusion only uses the compressed matrix
elements, without assuming invariance in advance.

For example, keep two labeled equal-solid-angle cells, continuous
$x\in(0,1)$ with Lebesgue measure, total area $4\pi R^2$, and densities
$\rho_1=R\sqrt{2x},\ \rho_2=R\sqrt{2(1-x)}$. In a radial vacuum
annihilated by the repaired focusing, Eq. (4.26) reads

$$
 U_0(x)=R(1-\epsilon)\frac{\sqrt2}{\sqrt{x}+\sqrt{1-x}} .
$$

For cap $tR(1-\epsilon)$ with $1<t<\sqrt2$, the accepted area fractions
form an interval of width $\sqrt{1-(2/t^2-1)^2}>0$. Already this
vacuum sector has infinite rank. At the exact round reading the
accepted singleton has zero Lebesgue measure. For a finite-rank
proposal, it is consequential whether the local area is a physical
continuous observable, whether the cap commutes with it, and which
angular coordinates survive the constraints. The original paper states
commutation with **total** area. That statement alone does not imply
the local strong commutation assumed here. Its symplectic potential
exhibits the local relative boost conjugate to the area density.
[Eqs. (4.23)–(4.27) and §5.1](https://arxiv.org/html/2611.34924v1#S4.SS3)
and [Eqs. (A.14)–(A.16)](https://arxiv.org/html/2611.34924v1#A1).

For the unmodified positive bare clock there is a stronger result in
a quantized pullback to one target-space geodesic. With $d$ independent
angular profiles, integrating their canonical pair inequalities against
the actual area weights produces an exact trace $16\pi G_N d$, independent
of how unevenly or coherently the area is distributed. It again forces
zero finite-reading projection if arbitrarily many independent radial
test pairs are retained. [Corner normalization, bound and checks](scripts/tensor_null_clock_area_fibers.py).
An independently quantized two-polarization family with overlapping
radial profiles also has a positive divergent floor; the restriction
of the classical fields was made before quantization.
[Nonlinear two-shear calculation](NULL_CLOCK_TWO_SHEAR_CELL.md).

### The local corner boost in the coupled symplectic form

There is a classical test for the local commutation needed above that
retains both polarizations and the angular identification. Work in the
incoming left cut's angular labels, $s_L=\mathrm{id}$, as in (A.12).
For a real weight $f$ in those labels, put
$K_f=\int_S f(y)\varrho_S^2(y)\epsilon_0/(8\pi G_N)$. In (A.14)
take the vector field $X_f$ with $\delta\lambda=f$ and with $K(y)$,
$z_L,z_R,Y=s_R,p_i=\widetilde t_{Ri}/(16\pi G_N)$ fixed. The
dependent left momentum follows from (A.12); its variation multiplies
$\delta s_L=0$. On this vector $\xi_j$, $\delta^y z_j$,
$\delta^o z_j$ and $\delta^y\varrho_S^2$ all vanish. The only
surviving contraction of (A.14) is the term
$\delta\lambda\wedge\delta K$, so

$$
                 \iota_{X_f}\Omega=dK_f .
$$

Changing the overall Hamiltonian sign convention reverses $X_f$.
The constraints at fixed total area identify boosts differing by a
constant in this computation. In particular, the relative boost of
two patches leaves the full **classical** expression (4.26) invariant.
The corner-radiation cross terms in (A.14) need not be small for this
statement. If arbitrary coordinates $y$ are used before the left
gauge choice, the weight is $f(s_L(y))$. Integrating against the
pulled-back area form makes the charge invariant under relabeling
the generators and their endpoints together. A physical identification
of left endpoints is an assumption of this observable.
[Coupled edge form, (A.11)–(A.16)](https://arxiv.org/html/2611.34924v1#A1.SS2)
· [Clock with corner factors, (4.26)](https://arxiv.org/html/2611.34924v1#S4.SS3)

**A quantization where the commutation is exact.** At finite angular
and radial resolution keep two positive patch charges $k_1+k_2=k$.
For example freeze the angular embedding and keep interacting radiative
coordinates $\zeta_i$ in each patch on a regular symplectic chart.
Up to corner sign conventions and the shift of the angle by $-2J$,
the potential is $\sum_i k_i(d\gamma_i+\alpha_i)$, with $\alpha_i$
the radiative one-form in (3.42). On a Darboux patch for $d\alpha_i$
write $\alpha_i=\sum_j p_{ij}\,dq_{ij}+dF_i$. Set
$P_{ij}=k_ip_{ij}$ and $\gamma_i'=\gamma_i+F_i$. At fixed total $k$,
choose

$$
x=\log(k_1/k_2),\quad
k_1=k/(1+e^{-x}),\quad
p_x=-k_1'(x)(\gamma_1'-\gamma_2').
$$

The original potential differs from $p_x\,dx+\sum_{ij}P_{ij}dq_{ij}$
by an exact form. The shear fields are functions of
$(x,q_{ij},P_{ij})$ independent of $p_x$, even if their dependence
on the radiative variables is nonlinear and mixes the two shears.
The log ratio runs over the entire real line while both areas remain
positive. In an arbitrary regular finite-dimensional chart for
(A.14), a noncritical $x$ also extends locally to a canonical chart
with $x$ as one coordinate. In such an adapted chart $\{x,z_j\}=0$
forces independence of its conjugate momentum. Local existence of the
chart supplies no global quantization by itself.

In the corresponding product Schrödinger quantization with a regular
$L^2(dx)$ factor, the Weyl kernel of any symbol independent of $p_x$
has the factor $\delta(x-x')$, obtained by doing its $p_x$ Fourier
integral. Real multipliers such as $k_i(x)$ therefore commute
strongly with the resulting fiber operators for the natural
decomposable realizations. This conclusion uses covariance under a
*linear* canonical translation in this chart and survives arbitrary
ordering within the remaining variables. Products, positive squares,
spectral exponentials, and the direct-integral closure of the clock
form (4.27) all preserve the fibers whenever the clock is defined.
Any self-adjoint strong-resolvent limit retaining the same corner
unitaries preserves this commutation as well. Consequently, in this
regular, boost-covariant realization **every** nonzero diamond
projection has infinite rank, regardless of the high-particle
dynamics inside the fibers. If the form has no finite vectors, there
is no accepted state. A nonzero finite-dimensional projection
commuting with a general patch charge can be supported only on its
point spectrum.

The paper constructs regular Gaussian canonical pairs in §4.2 and
states strong conservation of total area. It does not specify a
global boost-adapted quantum chart or prove equivalence for nonlinear
changes of chart. A physical angular quotient, discrete patch charges,
or a clock depending on the boost-conjugate momentum changes the
hypotheses. The classical calculation and the explicit quantum
realization do not establish which of these options holds in the
full gravitational theory.
[Incoming representation](https://arxiv.org/html/2611.34924v1#S4.SS2)
· [Definition of the proposed diamond space](https://arxiv.org/html/2611.34924v1#S5.SS1)

For a concrete check on chart dependence take one Schrödinger pair and
$u=q+\beta p^3$. The unitary conjugation implementing this canonical
shear sends $\hat q^3$ to $U^3$, with $U=\hat q+\beta\hat p^3$.
Plain Weyl quantization of the transformed classical symbol instead
gives $\operatorname{Op}^W(u^3)=U^3+3\beta\hbar^2\hat p/2$.
Thus even the classically commuting $u,u^3$ acquire a central
commutator $3i\beta\hbar^3/2$ under the latter prescription. The
underlying unitary conjugation preserves their exact commutation.
This example is an ordinary canonical pair and shows precisely which
quantization inference would need justification for a physical corner.
[Exact symbolic test](scripts/tensor_null_clock_quantum_transport.py)

**Matching the two corner charges.** The usual diagonal boost constraint
by itself preserves this continuous label. For example take left and
right patches with charge coordinates $k_L,k_R$ in a fixed finite
interval and Lebesgue measure. The diagonal boost acts by
$e^{i\eta(k_L-k_R)/\hbar}$. On smooth test functions, group averaging
with measure $d\eta/(2\pi\hbar)$ yields the physical pairing

$$
\int dk\,\langle\Phi(k,k),\Psi(k,k)\rangle_{
               \mathcal H_{L,k}\otimes\mathcal H_{R,k}} .
$$

This follows by Fourier inversion, or a Gaussian regularization of the
delta function. For constant separable multiplicity, compactly supported
smooth diagonal data extend to test functions of both variables, so
completion gives the full direct integral over the common charge.
Multiplication by the two patch clocks and their spectral projections
restricts fiber by fiber if they preserve the charge. On any accepted
set of positive measure the rank remains infinite. Simply taking the
kernel of $k_L-k_R$ in the *kinematical* tensor product gives zero
instead, because its diagonal has product measure zero. The averaging
measure and the Hilbert-space inner product are consequential here.
This example imposes only the matching of the boost charges, with no
further angular quotient or dynamical sewing determinant.

There is a related check that needs no model of group averaging. If the
incoming fixed-area space embeds isometrically in a larger GNS space and
the diamond projector restricts to its incoming clock projector, its
rank in the larger space is at least the incoming rank. On orthonormal
accepted states of one and the same total area $\mathscr A$, the squared
gluing weight in (5.23b) is $e^{-\mathscr A/(4G_N\hbar)}$ per state.
An infinite family would give an infinite trace of that positive
operator even at one area. Selecting a pure extension of the incoming
state cannot remove this family while preserving its overlaps and
clock measurements. [Incoming GNS embedding, (4.16)–(4.18)](https://arxiv.org/html/2611.34924v1#S4.SS2)
· [Corner gluing weight, (5.23b)](https://arxiv.org/html/2611.34924v1#S5.SS2)

**Finite rapidity test.** In a normalized accepted state let a patch
charge have probability density $p(k)$ with $\|p\|_\infty<\infty$.
If a rank-$d$ acceptance projector retains this state with probability
at least $1-\delta$ for every $e^{i\eta K_f/\hbar}$, $|\eta|\le T$,
then

$$
                 d\ \ge\ \frac{T(1-\delta)}
                                   {\pi\hbar\|p\|_\infty}.
$$

In the spectral representation, the Fourier transform of each
overlap with an accepted orthonormal basis vector $e_j$ has scalar
density $\langle e_j(k),\psi(k)\rangle$. Plancherel bounds its
integrated squared overlap over all rapidities by
$2\pi\hbar\|p\|_\infty\|e_j\|^2$. Summing and restricting to the
tested interval proves the inequality, also with spectral multiplicity.
It quantifies a consequence of approximate covariance without requiring
an exact continuum symmetry in a proposed finite detector.

**Which discrete profiles can preserve rotations?** Suppose a
finite-dimensional accepted subspace at total area $A>0$ reduces
all commuting patch-area operators. Assume their smearings
$f\mapsto\widehat A(f)$ on continuous functions on the sphere are
positive and linear, with $\widehat A(1)=A I$. Assume also that
rotations act continuously on the accepted subspace and transform the
patch labels covariantly. Simultaneous diagonalization on that finite
space gives finitely many joint profiles $\mu_1,\ldots,\mu_k$, each
a positive Borel measure. Rotations permute the set of profiles, but
each orbit is weakly continuous and $SO(3)$ is connected. Thus each
profile is rotation-invariant, hence $\mu_i=A\,d\Omega/(4\pi)$.
The restriction of every patch observable is scalar and has zero
variance there. In particular, merely discretizing anisotropic profiles
cannot give a fluctuating finite corner with all these symmetries.
The assertion assumes exact patch reduction in addition to rotation
covariance. Compression of commuting kinematical multipliers to a
space that they can leave need not give commuting patch observables.

For an explicit microscopic example with positive noncommuting patch
observables, evolving a spin quadrupole with exchange yields a finite
nonempty clock cap and a compact limiting clock including excited states.
Its constituent-spin test distinguishes the states that a collective
corner readout can miss. [Exchange dynamics and its refinement test](FOUR_SPIN_CROSSED_EXCHANGE_KINETIC.md#a-limiting-clock-with-radiative-excited-states)

## Smooth radial sampling in the free vacuum

For a bounded nonzero weight \(w\ge0\) supported on a compact subinterval of \((a,b)\), consider the cutoff Wick form of \(\frac14\int w(u)(Dx)^2du\). A vacuum-plus-two-particle sequence still has expectations tending to \(-\infty\), now at least logarithmically. The mechanism is the \(Vx\) term together with fixed Dirichlet endpoints. It also gives an explicit way to identify admissible *linear* smearings.

Here is the needed refinement of the mode estimate. With \(z=u-a\), \(h_n=y_n'(a)/k_n\), \(P=-1/(4u^2)\), define \(R_n^\pm(z)=\int_0^z e^{\pm ik_nr}P(a+r)y_n(a+r)dr\). These functions have uniformly bounded \(C^1\) norms by their integral definition. The initial-value formula gives
\[
 \begin{split}
 e^{-ik_nz}y_n &= h_n(1-e^{-2ik_nz})/(2i)
              +(R_n^--e^{-2ik_nz}R_n^+)/(2ik_n),\\
 e^{-ik_nz}(y_n'-ik_n y_n)&=e^{-2ik_nz}(k_nh_n+R_n^+).
 \end{split}
\]
Using \(f_n=c_ne^{-ik_nz}(y_n'-ik_ny_n-Vy_n)\) and the estimates for \(h_n,k_n\) above therefore gives
\[
 f_n=C\sqrt n\,e^{-2\pi inz/L}
       +\frac{\eta_n(u)}{\sqrt n}e^{-2\pi inz/L}
       +i\sqrt{\frac{\hbar}{4\kappa\pi n}}\,V(u)+O(n^{-3/2})
\]
with \(\sup_n\|\eta_n\|_{C^1}<\infty\), uniformly on the full interval. In particular, for real \(g\in C_c^2(a,b)\), integration by parts yields
\[
 \int g f_n\,du =
 i\sqrt{\frac{\hbar}{4\kappa\pi n}}\int gV\,du+O_g(n^{-3/2}).
\]
The linear smeared vacuum variance consequently has a logarithmic divergence precisely if \(\int gV\ne0\). When the moment vanishes, the variances sum absolutely. This agrees with the reduced-phase-space admissibility condition: the linear functional \(\int gDx\) has density \(-g'-Vg\), whose integral has to vanish for a Hamiltonian vector satisfying both endpoint conditions.

Set \(H_N=\sum_{n=1}^N1/n\). In the normalized oscillator superposition with coefficients \(1/\sqrt{nH_N}\) the shear is, on every closed interior subinterval \(K\),
\[
 g_N=i\sqrt{\frac{\hbar H_N}{4\kappa\pi}}\,V
       +O_{L^2(K)}(H_N^{-1/2}).
\]
Indeed the leading complex geometric sum is uniformly bounded on \(K\). The series \(\sum_{n\le N}\eta_n(u)e^{-2\pi inz/L}/n\) has bounded \(L^2(K)\) norm: one integration by parts bounds each cross inner product by \(O(1/|n-m|)\), and \(\sum_{m>n}1/[nm(m-n)]<\infty\) over all \(m,n\). The remaining errors are absolutely summable. Thus with \(\Gamma=\hbar\int wV^2du/(4\kappa\pi)>0\), the same two-state calculation gives
\[
 A/H_N\longrightarrow\Gamma/2,\qquad
 B/H_N\longrightarrow-\Gamma/4,\qquad
 E_N/H_N\longrightarrow\Gamma(2-\sqrt6)/4<0 .
\]
This conclusion concerns the weighted square obtained by retaining the full finite-cutoff shear before normal ordering. A product built solely out of a prescribed set of admissible smeared linear fields defines a different observable. The [smooth-window check](scripts/tensor_null_clock_positive_resolution.py) computes the linear coefficient and the two-particle energies in the continuum Bessel basis.

## What a finite resolution can preserve

The published disjoint-pair partition argument gives the asymptotic coefficient \(\pi/\sqrt{10}\) from \(\int u_1'u_2=\pi/4\) and the shape Gram determinant \(5/512\). At \(\epsilon=.1,v=1\), the selected pair sum divided by \(N^2\) is \(1.8018634\) for \(N=1\), \(2.8006339\) for \(N=16\) and \(2.8241027\) for \(N=4096\), tending to \(2.8241031\). The leading coefficient needs its finite-mesh remainder for these selected pairs.

At a fixed finite mode cutoff let \(\ell(t)=d(t)^T r\), \([r_i,r_j]=i\hbar J_{ij}\), with smooth \(d\). A scalar subtraction \(c(v)I\) can preserve monotonicity at mesh boundaries precisely when \(c(v_{j+1})-c(v_j)\le\inf\operatorname{spec}Q_{[v_j,v_{j+1}]}\) for each bin. In a width-\(h\) bin centered at \(t\),
\[
 \inf\operatorname{spec}Q_{\rm bin}
 =\frac{\hbar|d(t)^TJd'(t)|}{4t\sqrt{12}}h^2+O(h^3).
\]
For a proof factor the quadratic form by the row \(d(s)^T/(2\sqrt s)\) into \(B^*B\) with values in the bin's \(L^2(ds)\). The oscillator ground energy is \((\hbar/2)\|BJB^*\|_1\). Its antisymmetric kernel starts with \(d(t)^TJd'(t)(s'-s)/(4t)\). The kernel \(s'-s\) has exactly two singular values \(h^2/\sqrt{12}\); Taylor's remainder has Hilbert–Schmidt norm \(O(h^3)\) and bounded rank at fixed cutoff. Thus the maximal total subtraction on a refined mesh vanishes linearly. With monotonicity required at all \(v\), every scalar cumulative subtraction satisfies \(c(v)\le c(\epsilon)\), even without assuming \(c\) differentiable.

A different observable can retain positive monotone increments, vacuum darkness, the exact normal-ordered endpoint, and the phase-sensitive classical partial profile at large occupation. In finite Williamson coordinates \(q_k,p_k\) write \(Q_1=\sum_k \omega_k(q_k^2+p_k^2)/2\). In the linear shear replace \(q_k,p_k\) on the right by \(q_k F_k,p_k F_k\), where \(F_k=\sqrt{N_k/(N_k+1/2)}\). If the resulting directed probe is \(L(t)\), set \(\widetilde Q_v=\frac14\int_\epsilon^v L(t)^\dagger L(t)\,dt/t\). Each increment is positive and annihilates the vacuum. Endpoint Gram orthogonality makes all cross terms vanish on integration and gives exactly \(\widetilde Q_1=\sum_k\hbar\omega_kN_k\). Any unoccupied mode annihilates the state before the shear acts.

For a coherent input with populated mode set \(S\), let \(E\) be its classical full focusing and \(E_{0,S}=\sum_{k\in S}\hbar\omega_k/2\). Uniformly in \(v\), the magnitude of the difference between the corrected mean and the classical partial focusing is at most
\[
 E_{0,S}+\sqrt{E_{0,S}}\big(\sqrt{E+E_{0,S}}+\sqrt E\big).
\]
Indeed the squared integrated norm of the directed-probe change on those modes is bounded by \(E_{0,S}\) because \((\sqrt{N_k+1/2}-\sqrt{N_k})^2\le1/2\), with cross contributions cancelling at the endpoint. The unmodified coherent mean on those modes differs from its classical value by at most \(E_{0,S}\). This proves convergence as \(\hbar\) tends to zero at fixed classical energy and fixed populated modes, independently of added vacuum spectators in the fixed endpoint basis. The new probe is nonlinear in number and depends on the chosen modes. For an eigenfrequency of finite multiplicity \(d\), all modes in its eigenspace may share the basis-invariant factor \(\sqrt{N_{\rm block}/(N_{\rm block}+d/2)}\). No covariance or extension to fluctuating corners follows. [Independent finite-resolution checks](scripts/tensor_null_clock_positive_resolution.py)
