# Compact transverse holonomies on a square tube

24 December 2026 AST · Audit and estimates for review · [Route D Wave 28 §3.1](mass_gap_swarm_20261221/route_d_rg_bridge/WAVE28_PILLAR4_SYM27_WEIGHTED_EXIT_0649_AND_SQUARE_TUBE.md) · [Route E §1](mass_gap_swarm_20261221/route_e_redteam/PILLAR4_SQUARE_TUBE_2D_REDUCTION_ANALYSIS.md) · [Square criterion](WILSON_THIRD_GAP.md)

## 1. Where the dimensional reduction stops

Take the **compact Wilson action**, with $b>0$ multiplying the real normalized trace. Write the four periods as $(r,r,L,N)$ in lattice units. The two long directions form the base, with coordinate $v=(z,t)$. For $U(1)$ restrict the links on the two short axes $i$ to angles $\Phi_i(v)/r$ and put the other links at identity. Even on that restriction the excess action is
$$
  b r^2\sum_{i,v,\nu=z,t}
       [1-\cos((\Phi_i(v+\nu)-\Phi_i(v))/r)] .                      \tag{1}
$$
A particular lift of the angles has been chosen. At small difference $u$ each term gives $b u^2/2 - b u^4/(24r^2)+O(bu^6/r^4)$. The stiffness cancellation in W28-3A concerns this first quadratic term. At $r=1$ the full Abelian theory does factor into two XY models and the base gauge field. For $r>1$ the restriction has Haar measure zero and an effective action requires integrating over the omitted modes.

In fact for **every** $r\ge1$ the power $1/(2\pi b)$ in W28-3A is strictly too small for the Wilson Polyakov correlation to have that asymptotic exponent. For $O(2)$ there is even a strictly positive second angular harmonic, uniformly in $L,N$ for each $r,b$. Neither computation decides whether there is an infinite-strip gap at weak coupling. In particular they do not prove an $SU(2)$ spectral estimate.

## 2. A strict bound for the compact Abelian action

Write $P_v$ for the Wilson line around the first axis at any fixed second coordinate, and define
$$
 k(s)=\frac{I_1(s)}{I_0(s)},\qquad
                       \kappa_b=k(6b)<1 .
$$
Here $I_j$ is the Fourier coefficient of $e^{s\cos\theta}$ with normalized angular measure. The ratio $k$ is the mean of $\cos\theta$ and has derivative its variance, hence is increasing and 1-Lipschitz. Suppose $L,N\ge3$. For any real base function $f$ and any two base vertices $v,w$ we have
$$
 \log|\langle P_v\overline{P_w}\rangle|
 \le -f(v)+f(w)+\frac{b\kappa_b}{2}\sum_e(\nabla_e f)^2
                        + C(b,D)\sum_e(\nabla_e f)^4,                \tag{2}
$$
where $D\ge\max_e|\nabla_e f|$ and the sums count base edges once. The constant is independent of the periods.

To see this, use the [McBryan–Spencer complex rotation](https://doi.org/10.1007/BF01609854) on all first-axis links over base vertex $u$, shifting their angles by $i f(u)/r$. The integrand is entire and periodic, so the shifts preserve the integral. The insertion gives the first two terms. Taking absolute values replaces $b$ on each affected plaquette $p$ over $e$ by
$$
                  b+\delta_p=b\cosh(\nabla_e f/r).
$$
There are $r^2$ such plaquettes per base edge. In an interpolation to the modified partition function, each affected plaquette has mean cosine at most $k(6b+\sum_{p'\sim p}\delta_{p'})$, where one picks its first-axis link and sums over plaquettes incident to **that link**, including $p$. Indeed the chosen link occurs with coefficient $\pm1$ in that plaquette and, conditional on all other links, has a circular exponential density with field of modulus at most this argument. For a collapsed transverse direction any repeated occurrences which cancel can be dropped. Differentiating the log partition and using $k'\le1$ gives an increase at most
$$
             \kappa_b\sum_p\delta_p+C\sum_p\delta_p^2 .
$$
The last bound uses $2ab\le a^2+b^2$ and bounded incidence in both directions. Taylor's formula for $\cosh$ on $[-D,D]$ gives (2), including the factor $r^2/r^2$ in its quadratic term. The strict improvement comes from conditional integration, before taking a long-distance limit.

## 3. Two separated insertions

Take a planar separation $R=|v-w|$ with $4R\le\min(L,N)$, or use the infinite base as a thermodynamic limit. With $a=R/4\ge2$, set
$$
 l_a(u)=[\log a-\log(\max(1,|u|))]_+,\qquad
         f(u)=\lambda[l_a(u-v)-l_a(u-w)].
$$
Then $f(v)-f(w)=2\lambda\log a$ and for fixed $\lambda$
$$
         \sum_e(\nabla_e f)^2=4\pi\lambda^2\log a+O_\lambda(1),
           \qquad \sum_e(\nabla_e f)^4=O_\lambda(1).
$$
For one support outside radius two and away from the outer boundary, the sum over the two forward edges at $u$ is $|u|^{-2}+O(|u|^{-3})$ by Taylor expansion. Comparing with the integral over the centered unit squares incurs a summable error of the same order. The last two shells contribute $O(a^{-1})$ and the fourth powers are summable. The two supports are separated. This also gives a uniform bound on $D$.

Minimize (2) in the leading term with $\lambda=(2\pi b\kappa_b)^{-1}$. Uniformly over $r$,
$$
 \boxed{\displaystyle
   |\langle P_v\overline{P_w}\rangle|
            \le C_b R^{-1/(2\pi b\kappa_b)},\qquad
                \frac{1}{2\pi b\kappa_b}>\frac{1}{2\pi b}.}          \tag{3}
$$
The same proof allows the two insertions at different second coordinates, and hence also a normalized average over that coordinate. This contradicts the stated bare exponent even allowing subpower corrections. A faster power law or exponential decay is consistent with (3). The direction of the inequality matters for any claim of masslessness.

## 4. All charged states on the finite strip

There is also a clock version of the estimate which needs no assumption about overlap of an observable with the first state. Let $T$ be the positive $U(1)$ Wilson transfer on spatial periods $(r,r,L)$. Use the symmetry shifting every first-axis link by $\phi/r$. It acts with integer charges $q$ on gauge-invariant states since a $2\pi$ shift is a periodic gauge transformation. Let $E_q$ be the excitation energy at the top of that sector, with $+\infty$ for an empty sector. For each fixed $b$ and $q$, as $L\to\infty$,
$$
                E_q\ \ge\ \frac{q^2}{2 b\kappa_b L}
                                      -O_{b,q}(L^{-3}),              \tag{4}
$$
uniformly for $r\ge1$. To see this, insert the symmetry by angle $\phi$ on every time step. For real $\phi$ the resulting trace is $\sum_q e^{iNq\phi}\operatorname{Tr}_q T^N$ up to the choice of charge sign. The path integral shifts each temporal plaquette in direction one by $\phi/r$ with a common orientation. Its analytic periodic continuation gives the same Fourier series at $\phi=-ih$ for every real $h$, by contour shifting on compact strips. All terms are nonnegative there. The same mean-cosine bound as in §2 gives for $|h|\le1$
$$
       e^{N q h}\frac{\operatorname{Tr}_q T^N}{\operatorname{Tr}T^N}
          \le \exp\{N L[b\kappa_b h^2/2+C_b h^4]\}.
$$
The trace reading uses the spatial multiplication by half the Wilson weight, the positive temporal convolution with nonnegative Fourier coefficients, and the commuting projection onto gauge-invariant states. Any scalar transfer normalization cancels. Take $N\to\infty$ at fixed spatial lengths, using compactness and the strictly positive vacuum, and use $h=q/(L b\kappa_b)$ for large $L$. This proves (4). A lower bound vanishing with $L$ gives no corresponding upper bound for the gap.

## 5. A surviving angular harmonic for the full orthogonal group

Take $O(2)$ links $(\theta,\sigma)$ with $\sigma=\pm1$ and product
$(\theta,\sigma)(\psi,\tau)=(\theta+\sigma\psi,\sigma\tau)$. Use the real defining trace divided by two, which equals $\cos\theta$ for rotations and zero for reflections. Let $X$ be a transverse holonomy in the first direction and define the invariant function
$$
      A(X)=\mathbf1_{\det X=+1}\cos(2\arg X)
$$
with the value zero on reflections. For any $L,N\ge3$,
$$
 \boxed{\displaystyle
           \langle A(X)\rangle\ge
             2^{-2r^2}e^{-24br^2}
                   [e^{-b} I_1(b)]^{r^2}>0 .}                       \tag{5}
$$
Fix all determinant signs first. The numerator for any sign pattern with $\det X=+1$ is nonnegative, since the plaquette weights are either one or positive Fourier series of integer linear forms in the angles. The insertion is a cosine of such a form with nonnegative Fourier coefficients as well.

On the transverse two-torus containing $X$, use periodic coordinates $(i,j)$ with $X$ at $j=0$. Prescribe positive first-link signs and second-link signs $s_j$ positive except at $j=r-1$, where they are negative. There are $2r^2$ signs prescribed. Changing those signs affects at most $12r^2$ plaquettes and changes each normalized trace by at most two. Hence the probability of the prescription is at least $2^{-2r^2}e^{-24br^2}$ by comparison at fixed angles and fixed exterior signs.

All transverse plaquettes on this torus are rotations. Their phases are
$$
  \theta_1(i,j)+\theta_2(i+1,j)-s_j\theta_1(i,j+1)-\theta_2(i,j).
$$
Summing gives exactly $2\sum_i\theta_1(i,0)=2\arg X$ modulo $2\pi$. In the conditional numerator, use the $-1$ Fourier mode in every one of these plaquettes to cancel the positive exponential in $A$, and the opposite modes for its conjugate. All discarded contributions after integration are nonnegative. This gives at least $I_1(b)^{r^2}$ times the integral without those plaquettes. The conditional denominator is at most $e^{br^2}$ times that same integral. This proves (5), including the case $r=1$.

The sign sector used in this argument has no reflected plaquette in the transverse plane. Its nontrivial winding is enough to change the circular averaging. A reduction dropping all such contributions requires estimates on the induced terms and their effect on the long-distance limit. In particular the Abelian argument does not transfer unchanged to $O(2)$. Likewise matching two one-loop wall actions to two Ashkin–Teller bond energies determines the parameters of a comparison model. It does not determine all the other interactions of the compact $SU(2)$ integral.

## 6. Arithmetic checks

The [replay](scripts/wilson_compact_tube.py) checks the signed product in §5 as a group word for 28 transverse periods, including 1 and 2. The [interval file](data/wilson_compact_tube.json) includes seven values of the Abelian constants. At $b=1.50$ the lower bound on an asymptotic decay exponent in (3) is above $0.11255375996136$, whereas the bare answer is below $0.10610329539460$. Run `python3 -B scripts/wilson_compact_tube.py` with python-flint. The calculations verify examples only.
