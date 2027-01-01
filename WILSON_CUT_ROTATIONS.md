# Coordinated rotations on the physical Wilson cut

[Progress](WILSON_MASS_GAP_PROGRESS.md) · [Auxiliary-cut sweeps](WILSON_STAPLE_TRIG.md) · [Lean inequalities](UnifiedTheory/Audit/WilsonCutRotations.lean) · [Checks](scripts/wilson_cut_rotations.py) · [Record](data/wilson_cut_rotations.json)

A rotation of **any number of spatial links at once**, accepted with the stationary Metropolis probability, has exponentially small mean square effect on every bounded-energy state on the running sequence specified below. The estimate is on the original physical cut. Its cost depends on the sum of the squared angles, including for state-dependent rotations chosen from retained links. A second estimate bounds acceptance from below in the squared state itself.

The [posterior derivative estimate](external/yang_mills/ActualPosteriorMetricLowBand.txt) controls deterministic directions in an averaged metric. Here we compare finite changes and keep the one-tick loss in the bound on squared differences. The proof uses a translated transfer kernel tested between the absolute values of two physical wave functions. The translation can leave the gauge-invariant sector, so the full Haar operator norm matters.

**Update on the proposed lower bound.** The [two-neighbor estimate](WILSON_ROTATION_STABILITY.md) proves that all bounded physical energy states have cost $O(a/\sqrt b)$ at total angle $c/b$. The sufficient lower bound in §4 would therefore require the centered band to be empty eventually. The upper bounds and the sign test below are unaffected.

## 1. Statement

Use a finite three-dimensional periodic spatial rectangle of side lengths at least three and stationary infinite time in the ordinary isotropic four-dimensional $SU(2)$ Wilson action. Write $b>0$ for the coefficient of $1-\operatorname{Tr}(U_p)/2$. On product probability Haar $dx$ use the temporal-gauge kernel
$$
 K(x,y)=c\,w(x)w(y)\exp\!\left(b\sum_e x_e\cdot y_e\right),\qquad
 w(x)=\exp\!\left(\tfrac b2\sum_{p\ {\rm spatial}}\operatorname{Re}U_p(x)\right).
$$
Here $x_e,y_e$ are unit quaternions, the real part is the half trace and $c$ normalizes the top eigenvalue to one. The strictly positive kernel has a unique positive unit Perron vector $h$. It is gauge invariant by simultaneous gauge symmetry. The kernel is positive semidefinite by the power series of the exponential of a dot product and has norm one on the full Haar space. Integrating the temporal site gauges gives the same action on invariant functions. Thus $d\pi=h^2 dx$ and $Pf=h^{-1}K(hf)$ give the actual physical cut and one-tick transition on this sector.

Choose a set of spatial links. On each chosen link take an imaginary quaternion $v_e$ which may depend measurably on **all the unchosen links**. Write $v_e=0$ elsewhere. Use either left or right multiplication on each chosen link by $\exp(t v_e)$, denoting the resulting flow by $R_t$. This preserves Haar and has inverse $R_{-t}$ because the choices are fixed along the flow. Suppose $\sum_e|v_e|^2\le d^2$ pointwise. Put
$$
                 A=\tfrac92 b d^2,\qquad z=R_1 x.
$$
One step $M$ stays put with probability $1/2$. Otherwise it proposes $R_1 x$ or $R_{-1} x$ with equal probability, accepting a proposal $z$ with probability $\min(1,h(z)^2/h(x)^2)$. The reverse change of variables gives detailed balance in $\pi$. Laziness makes $M$ a positive self-adjoint contraction, with form
$$
 \mathcal D_M(f)=\langle f,(I-M)f\rangle_\pi
     =\tfrac14\int\min(h(x)^2,h(z)^2)|f(x)-f(z)|^2\,dx .           \tag{1}
$$
No computation of $h$ is assumed. These are estimates for the exact stationary acceptance rule. Gauge averaging a proposal preserves the estimate, as does taking an independent mixture.

Let $\|f\|_\pi=1$ and put
$$
 D_f=2\langle f,(I-P)f\rangle_\pi
     =\int|f(x)-f(y)|^2 h(x)K(x,y)h(y)\,dx\,dy .
$$
For $0<D_f\le1$ the physical-cut bound is
$$
 \boxed{\displaystyle
 \mathcal D_M(f)\le
   8\exp\left[-\left(\sqrt{\log(1/D_f)}-\sqrt{A}\right)_+^2\right].} \tag{2}
$$
Here $u_+=\max(u,0)$. At $D_f=0$ the function is constant. At $A=0$ there is no motion. More generally for $A>0$, $r\ge0$ and any $D_f$ we prove
$$
 \begin{aligned}
  \mathcal D_M(f)&\le (3+e^{A+r})D_f+4e^{-r^2/(4A)},\\
  \int |f(x)|^2\min(h(x)^2,h(R_{\pm1}x)^2)\,dx
    &\ge e^{-2(A+r)}
             \big(1-D_f-2e^{-r^2/(4A)}\big)_+^2 .                 \tag{3}
 \end{aligned}
$$
The second line concerns each proposed sign before laziness. At $d=O(1/\sqrt b)$ and $D_f\to0$ it is bounded below by a strictly positive constant depending only on the angle budget. At $d=o(1/\sqrt b)$ it tends to one, by taking $r=A^{1/4}$.

## 2. A score tail weighted by the physical state

Put $\ell(t)=\log K(R_t x,y)$ and $U=\ell'(0)$. Directly,
$$
                     |\ell''(t)|\le9b d^2=2A .                   \tag{4}
$$
In the kinetic term each coordinate costs at most $b|v_e|^2$. In a plaquette the twice differentiated product of four unit quaternions has norm at most $(\sum_{e\in p}|v_e|)^2$, including terms from differentiating two different factors. This is at most $4\sum_{e\in p}|v_e|^2$. Each link belongs to four spatial plaquettes, with coefficient $b/2$ in the kernel. Inverses have the same velocity and acceleration bounds. This proves (4) along the entire orbit.

Write $d\eta=h(x)K(x,y)h(y)\,dx\,dy$ and $\psi=|f|h$. The lower Taylor bound on $\ell(-s)$ gives, for $s\ge0$,
$$
 \int e^{-sU}|f(x)f(y)|\,d\eta
  \le e^{As^2}\int\psi(x)K(R_{-s}x,y)\psi(y)\,dx\,dy
  \le e^{As^2}.
$$
The last integral is at most one by Haar preservation, the operator norm and $\|\psi\|_2=1$. Markov's inequality with $s=r/(2A)$ bounds the integral of $|f(x)f(y)|$ on $U<-r$ by $T=e^{-r^2/(4A)}$. Since
$$
       |f(x)|^2\le |f(x)-f(y)|^2+2|f(x)f(y)| ,
$$
we obtain
$$
          \int_{U<-r}|f(x)|^2\,d\eta\le D_f+2T .                 \tag{5}
$$
This is the step needed for functions that concentrate on rare configurations. A tail probability under the unweighted vacuum alone would be insufficient.

On $U\ge-r$ the other Taylor bound gives $K(x,y)\le L K(z,y)$ with $L=e^{A+r}$. Let $p(x)$ be the conditional probability of this good event given $x$ in $\eta$. Then $h(z)/h(x)\ge p(x)/L$ by the Perron equation. Average $p(x)^2/L^2$ against $|f|^2\,d\pi$ and apply Jensen and (5). This proves the acceptance bound in (3) for the forward proposal. Reversing all velocities proves it for the backward proposal too.

## 3. The accepted differences

In four times (1) first integrate over the part with $|f(x)|\ge |f(z)|$. Put $m=\min(h(x)^2,h(z)^2)$. Insert the conditional density $K(x,y)h(y)/h(x)$, of integral one in $y$. On the good event use
$$
 \frac{m}{h(x)} K(x,y)
       \le \min\{h(x)K(x,y),\,Lh(z)K(z,y)\}.
$$
The first bound follows from $m\le h(x)^2$, the second from $m\le h(x)h(z)$. Split the difference through $f(y)$ by
$$
     |f(x)-f(z)|^2\le2|f(x)-f(y)|^2+2|f(z)-f(y)|^2 .
$$
Using the two bounds in order, dropping the restrictions after bounding the integrands, and changing $x$ to $z$ in the second integral costs at most $2(1+L)D_f$. On the bad event the difference squared is at most $4|f(x)|^2$ on this part, hence the cost is at most $4(D_f+2T)$ by (5). On the other part interchange $x,z$ and use the reversed flow. The same two bounds apply. Adding and dividing by four proves the first line of (3).

For $u=\sqrt{\log(1/D_f)}>\sqrt A$ take $r=2\sqrt A(u-\sqrt A)$. Then $L D_f=T=e^{-(u-\sqrt A)^2}$ and $D_f\le T$. This proves (2). For $u\le\sqrt A$ use $\mathcal D_M(f)\le1$.

## 4. Band exclusion and the missing lower bound

Let $a$ be the physical tick and $\Pi$ the projection onto physical energies at most $E_*$, including the vacuum. Every unit vector in this band satisfies $D_f\le2aE_*$. Thus for fixed $E_*>0$ and $\log(1/a)/b\to\gamma>0$,
$$
 \sup_{f=\Pi f,\ \|f\|=1}\mathcal D_M(f)\le
       \exp[-(\gamma-o(1))b]\qquad\text{if } d=o(1).
$$
At a fixed $d<\sqrt{2\gamma/9}$ the available rate is $(\sqrt\gamma-3d/\sqrt2)^2$. These statements concern the accepted form. For an actual stationary step the expected squared change is twice that form. The positive acceptance statement in §1 applies at the smaller scale $d=O(1/\sqrt b)$.

For a sequence of such lazy operators $M_i$ the product $W=M_k\cdots M_1$ satisfies
$$
                  \|(I-W)f\|^2\le\sum_i\mathcal D_{M_i}(f).        \tag{6}
$$
Indeed put $v_0=f$, $v_i=M_i v_{i-1}$, $B_i=I-M_i$. The total loss $D=\|f\|^2-\|v_k\|^2$ is at least $\sum_i\|B_i^{1/2}v_{i-1}\|^2$ since $I-M_i^2\ge B_i$. Telescoping and Cauchy–Schwarz give $\Re\langle f,f-v_k\rangle\le\sqrt{D\sum_i\mathcal D_{M_i}(f)}$. Expand the square and use $2\sqrt{DS}-D\le S$. Thus when $d=o(1)$ uniformly, even $k\le e^{\eta b}$ such motions have vanishing squared effect for any $\eta<\gamma$. The choice of operators can depend on the input function under test. Each individual operator must still be a stationary contraction as specified in §1.

There is a corresponding upper bound on **sources**. Let $\varepsilon$ be the right side of (2) evaluated at $D_f=2aE_*\le1$. By taking adjoints in $\|(I-M)^{1/2}\Pi\|^2\le\varepsilon$,
$$
                \|\Pi (I-M)^{1/2}g\|^2\le\varepsilon\|g\|^2 .
$$
In particular if $g$ belongs to the spectral subspace of $I-M$ above $\tau>0$, then $\|\Pi g\|^2\le(\varepsilon/\tau)\|g\|^2$. The projection $\Pi$ is extended by zero off the physical space. This excludes signals that are substantially changed by one of these motions.

**A physical-cut criterion.** Take $d\le c/b$ for a fixed $c$. If for every unit centered state in a fixed positive physical band there is such a motion with $\mathcal D_M(f)\ge\kappa a$ for one common $\kappa>0$, (2) forces
$$
 D_f\ \ge\
   \exp\left[-\left(\sqrt{9c^2/(2b)}
                       +\sqrt{\log(8/(\kappa a))}\right)^2\right]
   \ \ge\ \frac{\kappa a}{8}\exp[-3c\sqrt{2\gamma}-o(1)] .        \tag{7}
$$
Testing eigenstates gives a positive lower bound in physical energy, since $2(1-e^{-aE})\le2aE$. One could choose a different motion for each eigenstate. When the motion acts on many links its individual angles may be very small. In particular an ordinary complete sweep moving every link by order $1/b$ is outside this **total** angle budget. The [auxiliary-cut comparison](WILSON_STAPLE_TRIG.md) has a different advantage for those sweeps.

No lower bound of the stated size for some motion of every possible slow state has been established. Near invariance under all the tested moves could still occur for a collective observable. Equation (7) is a sufficient test, and the continuum mass gap is open.

## 5. Verification

The [Lean file](UnifiedTheory/Audit/WilsonCutRotations.lean) checks the scalar estimates for the four velocities, kernel curvature coefficient, two accepted weights, loss split and optimized exponents. The [finite replay](scripts/wilson_cut_rotations.py) also counts spatial plaquette incidences, checks the accepted weights with exact fractions, checks 60 quaternion path flips from §6, and tests the score tail, acceptance and Dirichlet form for a finite circle transfer with two wells. The circle uses discrete shifts and integral extrapolation steps so they preserve counting measure. It is a test of the inequalities, separate from the four-dimensional Wilson argument. The Haar integrals, spectral facts and asymptotic arguments above are analytical.

## 6. A sign test on the raw reading

Here is one direct spectral exclusion that does not require identifying eigenvectors of a Metropolis operator. It is a sign under a specified link motion, distinct from [a sign under spacetime reflection](WILSON_ODD_UPPER.md). For any physical reading $g$ obeying
$$
                      g(R_1 x)=-g(x)\qquad\text{Haar a.e.}
$$
we have
$$
 \boxed{\displaystyle
       \|\Pi g\|_\pi^2\le\min\{1,\,40aE_*+84A\}\|g\|_\pi^2.}     \tag{8}
$$
The sign is imposed on $g$ itself before multiplying by the Perron density. No ordinary mean subtraction is needed. The projection includes the vacuum.

**Proof.** It suffices to consider $0<A\le1/84$ for positive $A$, since above that threshold the bound is trivial. Let $f=\Pi f$ and $\|f\|=1$. Use $r=1$ in (3), $e^{1+1/84}<3$ and $e^{-1/(4A)}\le4A/e$ to obtain $\mathcal D_M(f)\le6D_f+6A$. We also need
$$
    \int |f(x)|^2 h(x)^2
             \left(1-\frac{h(z)^2}{h(x)^2}\right)_+^2\,dx
                         \le4D_f+36A .                            \tag{9}
$$
In fact $h(z)/h(x)$ is the conditional mean of $K(z,y)/K(x,y)$ given $x$ in $\eta$. The positive part of one minus the latter ratio is at most $\min(1,A+(-U)_+)$ by (4). Moreover
$$
 \begin{aligned}
 \int |f(x)|^2\min(1,A+(-U)_+)^2\,d\eta
    &\le A^2+\int_0^{1-A} 2(A+r)(D_f+2e^{-r^2/(4A)})\,dr\\
    &\le D_f+A^2+4A\sqrt{\pi_{\rm math} A}+8A\le D_f+9A .
 \end{aligned}
$$
The first line integrates (5) over the level sets of the truncated square. The second extends the Gaussian integrals to infinity and uses $A+4\sqrt{\pi_{\rm math} A}\le1$ for $A\le1/84$, with $\pi_{\rm math}$ the circle constant. Conditional Jensen and $(1-u^2)_+\le2(1-u)_+$ for $u\ge0$ now give (9). Use the same argument in the reverse direction.

Put $p=h(x)^2$, $q=h(z)^2$, $m=\min(p,q)$. By changing variables in the pairing and using the sign,
$$
  |\langle f,g\rangle_\pi|^2
     \le \tfrac12\|g\|_\pi^2\int
                 \frac{|p f(x)-q f(z)|^2}{p+q}\,dx .
$$
Indeed $\int (p+q)|g(x)|^2 dx=2\|g\|_\pi^2$. Split the numerator before squaring into $m(f(x)-f(z))$ and $(p-m)f(x)-(q-m)f(z)$. At most one term of the latter difference is nonzero. Using $m^2/(p+q)\le m/2$ and bounding the square by twice the sum of squares, the multiplier of $\|g\|_\pi^2$ is at most
$$
      2\mathcal D_M(f)+2(4D_f+36A)\le20D_f+84A .
$$
Take the supremum over $f$ and use $D_f\le2aE_*$. If $A=0$, the sign forces $g=0$.

**A path flip in the original fine links.** The proof of (1)–(9) only used a Haar-preserving flow with the stated velocity and acceleration bounds along the orbits. It also applies when the velocities depend on moving links but are constant along each orbit in the chosen link frames. For a path of $m$ distinct links write $u_j$ for its oriented factors and $P_j=u_1\cdots u_j$ with $P_0=1$. For a unit imaginary quaternion $V$ define
$$
        u_j(t)=P_{j-1}^{-1}\exp(t\pi_{\rm math} V/m)P_{j-1}u_j .
$$
This triangular change preserves product Haar and $P_j(t)=\exp(jt\pi_{\rm math} V/m)P_j$. The new prefixes conjugate the generator exactly as the old ones did, so the velocities are constant on the orbit and the group law holds. A reversed fine link uses the corresponding right multiplication after inversion. Thus $P_m(1)=-P_m$ with total squared speed $\pi_{\rm math}^2/m$. Arbitrary simultaneous flips on edge-disjoint paths cost the **sum** of these squared speeds.

Consequently an odd reading under this specific transformation has squared band fraction at most
$$
                    40aE_*+378\pi_{\rm math}^2 b/m               \tag{10}
$$
for one path. This tends to zero for $m/b\to\infty$ and $a\to0$, and is $O(ab)$ for $m$ of order $1/a$. A fundamental Wilson loop on a path with distinct links is an example. A function may also depend on the internal path links if the full sign identity holds. For a closed path one may choose $V$ fixed in a starting frame. Physical readings must still be gauge invariant.

The [conditional Fourier proof](WILSON_PATH_SIGN.md) strengthens (10) to $16e^{2aE_*-m/(19b)}$ for $b\ge1$, including internal path dependence under this sign. The [graph estimate](WILSON_GRAPH_EXCLUSION.md) handles collections of product readings on a grid without this sign constraint. No sign identity is implied for all slow states, nor for arbitrary observables odd under spacetime reflections.
