# Timing an odd record and sharpness of the inverse fourth moment

[Odd spectral bound](WILSON_ODD_UPPER.md) · [Posterior construction](WILSON_LOCAL_RECORD_UPPER.md) · [Fourier bounds](WILSON_ODD_DENSITY.md)

For a single bit made from a bounded reading odd under all four reflections, displacement Fisher information has an integrable **fifth** time moment. The information for distinguishing two neighboring positions has the same moment bound. These estimates retain the variance factor even when the bit is nearly determined at some conditioning values.

The powers are sharp on reflection and transfer grounds. An explicit family of local Gaussian lattice actions gives bounded odd signs for which **any prescribed unbounded increasing weight** can spoil the moment bounds, even a logarithmic weight. The family has more and more light species. It fails the uniform reference-pressure input of the Wilson problem. It is an obstruction to arguments using the spectral and posterior inequalities alone.

## 1. A Wilson bound on timing information

Use the setting of [the odd estimate, §§1 and 8](WILSON_ODD_UPPER.md). In one time direction let $F$ be odd in all four directions, $|F|\le1$, in a cube of side $a$, with limiting ordinary second moment $U$. Draw a private sign of conditional mean $F$ and translate the same prescription to start at lag $t>0$. Let $m_t$ be its conditional mean given the closed opposite half of the ring, or equivalently the two bounding cuts. Use a common ordered extraction for the posterior process as in [the local record construction](WILSON_LOCAL_RECORD_UPPER.md#2-the-posterior-has-a-spectral-gram-matrix). Write $\nu$ for the reflected finite-energy measure in this direction. The sign is fair, $\nu$ has no static atom and
$$
   S(t)=\mathbb E m_t^2=\int e^{-2tE}\,d\nu,\qquad
   \|m^{(j)}_t\|_2^2=\int E^{2j} e^{-2tE}\,d\nu .                  \tag{1}
$$
Indeed the posterior Gram matrix at $t,s$ is the same heat integral at $t+s$. The heat-function isometry constructs the derivatives in $L^2$, and integrating the third derivative supplies a twice continuously differentiable sample version on compact positive intervals. This uses the compactness of the countable posterior vectors and the positive-gap spectral limits. The paths describe the limiting experiment. No cutoff derivative with respect to an integer translation is needed.

Put
$$
 \mathcal G(t)=\mathbb E\frac{|m'_t|^2}{1-m_t^2},
 \qquad
 K_h(t)= I(B;\ \text{observed sign},\ \text{opposite half}) .
$$
At $|m_t|=1$ set the integrand to zero. Here $B$ is a fair independent bit selecting lag $t$ or $t+h$, $h>0$. The experiment uses the same exterior in both cases. The first quantity is displacement Fisher information. The second is the expected Jensen–Shannon divergence between the two posterior Bernoulli laws.

For $0<r<t/2$ one has
$$
 \boxed{\begin{aligned}
  \int E^2e^{-2tE}\,d\nu &\le \mathcal G(t)
                                  \le 2r^{-2} S(t-2r),\\
  \tfrac18\int e^{-2tE}(1-e^{-hE})^2\,d\nu &\le K_h(t)
                                  \le \frac{h^2}{2r^2} S(t-2r).
 \end{aligned}}                                                    \tag{2}
$$
In particular, taking $r=t/4$ gives
$$
 \begin{aligned}
  \frac{15}{8}\int E^{-4}\,d\nu
       &\le \int_0^\infty t^5\mathcal G(t)\,dt
       \le 192\int E^{-4}\,d\nu,\\
  \int_0^\infty t^5 K_h(t)\,dt
       &\le 48 h^2\int E^{-4}\,d\nu .
 \end{aligned}                                                     \tag{3}
$$
The sum of the inverse moments over all four time directions is at most $260(2a)^4 U$ by [the odd estimate (2)](WILSON_ODD_UPPER.md#4-when-all-signs-are-negative).

### Proof of (2)

Let $A=\sqrt{S(t-2r)}$ and $M=\sup_{t-r\le s\le t+r}|m''_s|$. By (1), for $s>t-2r$,
$$
       \|m_s^{(j)}\|_2\le A \left(\frac{j}{e(s-t+2r)}\right)^j.
$$
Consequently $\|m'_t\|_2\le (3/16)A/r$. Starting at $t+r$ and integrating the third derivative back over the interval gives
$$
  \|M\|_2\le\frac A{r^2}
     \left[\left(\frac{2}{3e}\right)^2+
                   \left(\frac3e\right)^3\int_1^3 u^{-3}du\right]
       \le\frac{89}{128}\frac A{r^2},
$$
using $e>8/3$. Write $\theta=4/5$. On $|m_t|\le\theta$, divide the squared derivative estimate by $1-\theta^2$. On the other event, of probability at most $A^2/\theta^2$, put $y=1-|m_t|$. Nonnegativity of $1-\operatorname{sign}(m_t)m_s$ gives
$$
         |m'_t|\le y/l+Ml/2\quad(0<l\le r).
$$
Use $l=\min(r,\sqrt{2y/M})$ with the limiting conventions. This gives $|m'_t|^2/y\le 2M+4y/r^2$ for $y>0$, and the derivative vanishes at $y=0$. On the rare event divide by $1+|m_t|\ge1+\theta$ and apply Cauchy–Schwarz to $M$. The total multiplier of $A^2/r^2$ in the Fisher bound is at most
$$
   \frac{(3/16)^2}{1-\theta^2}+
   \frac{2(89/128)}{\theta(1+\theta)}
       +\frac{4(1-\theta)}{\theta^2(1+\theta)}<2.
$$
The lower bound follows by dropping the denominator. For $K_h$, Pinsker at the two posterior laws against their average gives the lower bound $\mathbb E(m_t-m_{t+h})^2/8$. For the upper bound, the squared distance of the square-root probability vectors dominates the Jensen–Shannon divergence. Integrating those vectors along the path gives at most $(\int_t^{t+h}\sqrt{\mathcal G(s)}\,ds)^2/4$ by Minkowski, first regularizing both probabilities by adding a common $\epsilon>0$ before taking square roots. Apply the first line of (2) with the same $r$ and use monotonicity of $S$. Equation (3) follows by Tonelli.

### Exactly what exponential weighting would require

For every $\mu>0$ and fixed $h>0$ the following three conditions are equivalent for this one mark and direction.

1. $\int_0^\infty t^5 e^{2\mu t}\mathcal G(t)\,dt<\infty$.
2. $\int_0^\infty t^5 e^{2\mu t}K_h(t)\,dt<\infty$.
3. $\nu((0,\mu])=0$ and $\int_{E>\mu}(E-\mu)^{-6}\,d\nu<\infty$.

The lower bounds in (2) prove necessity of the third condition, since both energy multipliers are positive on $E>0$ and bounded below at and just above $\mu$. For sufficiency use (3) on a finite time interval. Above $4r$ use any fixed $r>0$ in (2) and change variable $s=t-2r$, so $t\le2s$. Integrating $s^5e^{-2s(E-\mu)}$ gives a constant times $(E-\mu)^{-6}$. This identifies the missing input even at the endpoint. A common positive exponential rate over all these marks would exclude a common open interval by [the odd witness argument](WILSON_ODD_UPPER.md#5-every-surviving-band-has-a-witness-in-the-class-of-2).

## 2. A local Gaussian model with the same reflection signs

Here is a family on periodic hypercubic lattices with spacing $1/D$. A single species has a real variable $B_j$ on each oriented three-face normal to axis $j$. Give it the transformation of a three-form, or equivalently a pseudovector. Reflection in axis $i$ leaves the normal component $B_i$ even and makes the other three components odd. Define $\delta B$ on four-cells as $D$ times the sum of the four outgoing minus incoming face values, using the positive-axis conventions for the components. The action at mass $m>0$ is
$$
             \frac{1}{2D^4}
       \left(\sum_{\rm cells}(\delta B)^2+
                        m^2\sum_{\rm faces} B_j^2\right).          \tag{4}
$$
It is strictly positive definite and local. The cell variable $\delta B$ is odd under each reflection. In the discrete Fourier transform the divergence has symbol $d$ with $d d^*=|\widehat k|^2$, $\widehat k_j=2D\sin(k_j/(2D))$, up to harmless staggering phases. The covariance multiplier for the cell variable against physical-volume smearing is
$$
      d(m^2 I+d^*d)^{-1}d^*
         =\frac{|\widehat k|^2}{|\widehat k|^2+m^2}
         =1-\frac{m^2}{|\widehat k|^2+m^2}.                       \tag{5}
$$

The cut variables in direction $i$ are the normal faces on a cut plane. Conditional on two such cuts the complementary arcs are independent, and for opposite cuts reflection interchanges the halves. There is also a positive one-step transfer. At transverse momentum $p$ write $z$ for the forward time difference of the normal component and $w$ for the three tangential components in that step. Completing the square in $w$ in $|z+d_{\perp}w|^2+m^2|w|^2$ leaves
$$
                           \frac{m^2}{m^2+|\widehat p|^2}|z|^2 .
$$
The step kernel, up to a constant, thus consists of a positive Gaussian convolution on the real normal components between the two half mass factors. Its Fourier transform as a convolution is nonnegative. This proves positivity in each of the four axis readings of the very same action. In particular the posterior Gram property used in (1) is present.

Use independent species at masses $0<m_n\le1$ and weights $w_n>0$ with $\sum_n w_n=1$. Keep only finitely many species at each cutoff, increasing their number to infinity. Form the local cell field $\Psi=\sum_n\sqrt{w_n}\,\delta B^{(n)}$ with the cutoff list. In the ordered mesh and volume limits its covariance on smooth compact smearings is the Fourier multiplier
$$
                \widehat C(k)=\sum_n w_n\frac{|k|^2}{|k|^2+m_n^2}. \tag{6}
$$
Indeed all multipliers in (5) lie in $[0,1]$, so the omitted species cost at most their total weight times the squared smearing norm. At a fixed period, convergence for trigonometric polynomials follows by the symbols, and approximation in squared norm suffices for smooth periodic tests. At infinite volume take the ordinary Fourier Riemann sums for each fixed species and then use the same tail bound. Gaussian joint moments and the laws of signs of nondegenerate smearings pass to the limits. All comparisons here can also use a common extraction of the opposite-half posteriors as in §1. There is no need for a limiting random vector of all the unscaled face fields.

## 3. One bounded sign with a prescribed slow tail

Take a nonnegative smooth bump $g$ of integral one supported strictly inside the centered four-cube of side $a$, even in each coordinate and invariant under axis permutations. Use the mark $F=\operatorname{sign}\Psi(g)$ with value zero on ties, approximating the smearing symmetrically at finite cutoff. It is bounded by one and odd in every coordinate. Its unsquared Gaussian argument has variance $V>0$ finite by (6).

In each time reading the reflected, **linear** measure of $\Psi(g)$ has a contribution from the $n$th species
$$
 d\zeta_n=
      w_n m_n^2 e^{-aE}
       \left|\int g(s,x)e^{Es-i p\cdot x}\,ds\,d^3x\right|^2
       \frac{d^3p}{2(2\pi)^3 E},
       \qquad E=\sqrt{m_n^2+|p|^2}.                              \tag{7}
$$
In fact the constant in (5) becomes a contact term and drops out between the separated supports. The negative propagator is multiplied by the negative reflection sign. Transforming $(k_i^2+E^2)^{-1}$ in time gives $e^{-E|t|}/(2E)$. This proves (7), including at zero gap by the interior support of $g$. In particular the limiting measures satisfy the Euclidean relativistic cone, stronger than the componentwise cone. The total mass of $\zeta=\sum_n\zeta_n$ is at most $V$ by Cauchy–Schwarz.

For two centered unit-variance normal variables of correlation $r$, the sign correlation is $2\arcsin(r)/\pi$ by the angle of the two half-planes. Expanding in the reflected cross covariance gives the sign measure
$$
          \nu=\frac2\pi
              \sum_{\ell\ge0}\frac{\binom{2\ell}{\ell}}
                {4^\ell(2\ell+1)}
                  \left(\frac{\zeta}{V}\right)^{*(2\ell+1)} .       \tag{8}
$$
Convolution adds energies and momenta, and the coefficients are positive with total sum one including $2/\pi$. The expression is justified by absolute convergence even when the total normalized linear mass equals one. In particular there is no static atom. Each reflected pairing is that of a genuine bounded mark. The ordinary covariance is positive definite by construction.

There are constants $c,C>0$ depending on the smearing and $V$ such that for every sufficiently small $m_n$
$$
       \nu\{m_n\le E\le2m_n\}\ \ge\ c w_n m_n^4,\qquad
                         \int E^{-4}\,d\nu \le C .                \tag{9}
$$
For the first statement retain the linear term in (8) and $|p|\le m_n$ in (7). The smearing transform tends uniformly to one there and $m_n^2 d^3p/E$ has mass of order $m_n^4$. For the second, on $E\le1$ each linear term costs at most
$$
       C w_n m_n^2 \int_0^\infty
                    \frac{r^2}{(r^2+m_n^2)^{5/2}}\,dr=C w_n/3
$$
in the inverse moment. Above one use the total mass. The inverse moment of each convolution power of the normalized linear measure costs at most its first inverse moment, since the total energy dominates its first summand and the other total masses are at most one.

## 4. No universal improvement by an extra slowly growing factor

Let $L(t)\ge1$ be any nondecreasing function tending to infinity. Choose $w_n=2^{-n}$ and masses decreasing so fast that $m_{n+1}<m_n/4$ and $L(1/(2m_n))\ge 4^n$. The intervals in (9) are disjoint. Equation (9) proves
$$
     \int E^{-4} L(1/E)\,d\nu=\infty,\qquad
     \limsup_{v\downarrow0}
           L(1/v)\,\frac{\nu(0<E\le v)}{v^4}=\infty .             \tag{10}
$$
The unweighted inverse moment remains finite. For the fair sign let $I(t)$ denote its ordinary information about the opposite half. Then $S(t)/2\le I(t)\le S(t)$. Using (1)–(2), on $1/m_n\le t\le2/m_n$ each of $I(t),\mathcal G(t),K_h(t)$ is bounded below respectively by constants times
$$
                    w_n m_n^4,\qquad w_n m_n^6,\qquad
                                  h^2 w_n m_n^6 .
$$
Here $h>0$ is fixed and $n$ sufficiently large. Thus
$$
     \int_1^\infty L(t)
             [t^3 I(t)+t^5\mathcal G(t)+t^5 K_h(t)]\,dt=\infty
$$
even with any single one of the three terms retained. Each unweighted integral is finite. For the ordinary block score $D_N$ of [the odd estimate (8)](WILSON_ODD_UPPER.md#6-an-ordinary-block-test-with-a-fixed-budget), take $N$ with $1/m_n\le 2aN\le2/m_n$. On that band its geometric multiplier is bounded below by a constant times $N^2$. Consequently $\sum_N N L(2aN)D_N=\infty$ as well.

## 5. Limits of the comparison

The Gaussian model has real local actions, all-axis reflection positivity, independent halves given the cuts and the stated limiting spectral cone. It has no Wilson plaquette dynamics. In particular it fails the one-reference bound [A6](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/directions.md). At any fixed physical side $P$ each species has a spatially constant normal mode. After integrating the tangential components its Gaussian chain has lattice frequency
$$
                \omega_D=2D\,\operatorname{arsinh}(m_n/(2D)).
$$
Indeed the quadratic form on the chain has temporal symbol $2D^2(1-\cos\theta)+m_n^2$, whose inverse decays on the infinite chain by the ratio $e^{-\omega_D/D}$. Equivalently its Perron-transformed one-step transition is Gaussian with that regression coefficient, as follows by completing the square against the positive Gaussian eigenfunction. At period $PD$ the integral of the diagonal regression density is $(1-e^{-P\omega_D})^{-1}$. Each such factor is at least $(1-e^{-P})^{-1}>1$. The product diverges as the number of species increases. The full bulk-subtracted trace dominates the Perron-normalized trace by pressure monotonicity in the other axes, so it also violates the fixed-reference estimate.

Consequently the examples rule out upgrades based on the odd spectral budget and the local conditional-expectation identities by themselves. They do not rule out using the uniform Wilson pressure input more strongly. Proving the exponential bound for the actual nonabelian vacuum still requires a new estimate.

## 6. Reproducibility

Run `python3 -B scripts/wilson_odd_sharpness.py` to reproduce [the finite record](data/wilson_odd_sharpness.json). The [script](scripts/wilson_odd_sharpness.py) checks the Fisher constants, the four Schur complements for a sample mode, the radial primitive and 696 posterior Gram entries on 18 Gaussian rings using exact arithmetic. For $L(t)=1+\log_2(t)$ at $t\ge1$, it also checks the first six partial sums for $m_n=2^{-4^n}$ and $w_n=2^{-n}$. The unweighted sum stays below one while the sum weighted by $L(1/(2m_n))$ reaches 126. The script does not verify continuum convergence or the exponential rate for Wilson.
