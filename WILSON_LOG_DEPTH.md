# A logarithmic lower bound on Wilson seam depth, uniform up to arbitrarily large coupling

24 December 2026 AST · Proof for review · [Midpoint construction](WILSON_MIDPOINT_TRIALS.md) · [Earlier obstruction for full updates](WILSON_GROWING_SLAB.md) · [Two wirings](WILSON_TWO_WIRINGS.md)

## 1. What is ruled out

Let $N=4L$ and $V=N^3$. Use ordinary $SU(2)$ Wilson weight $e^{b\,\mathrm{Tr}(U_p)/2}$, spatial periods $N$, time $2L$. On the two temporal steps entering $0,L$ use coefficient $sb$, $0\le s\le1$. As in the [trial formula](WILSON_MIDPOINT_TRIALS.md#1-exact-residual), $Y$ is the derivative of the log unnormalized weight in $s$, and $X_s=Y-\mathbb E_sY$. For an integer $k\ge1$ retain the two closed time intervals
$$
        [k,L-1-k],\qquad [L+k,2L-1-k] .                              \tag{1}
$$
Keep the spatial links on them and the temporal links internal to them. Denote the resulting data by $\mathcal R_k$. Each omitted passage has length $d=2k+1$ between retained cuts. Write $p_s$ for the density of these retained data with respect to product probability Haar.

**Claim.** For every $b_*>0$ there is a $c_*>0$ such that for $b\ge b_*$, $k\le c_*\log N$, uniformly as $N\to\infty$,
$$
       \int\sqrt{p_0 p_1}=o(1),\qquad
       \liminf \int_0^1\|X_s-R_s\|_s^2\,ds\ \ge\ \pi^2
           \quad\text{if}\quad \mathbb E_s[R_s\mid\mathcal R_k]=0 . \tag{2}
$$
The limit inferior is along any such sequence. The condition on $R_s$ allows the **entire orthogonal complement** of the exterior data, including dependence on those data as parameters. The affinity also vanishes if we replace $p_0$ by the product of the two separate marginals of $p_1$.

For the second assertion, conditional expectation contracts the residual onto $\partial_s\log p_s$. The unit vector $\sqrt{p_s}$ has squared speed $\tfrac14\|\partial_s\log p_s\|_{p_s}^2$, so the integral is at least $4\arccos^2\int\sqrt{p_0p_1}$. All differentiations are on finite products with smooth strictly positive density. The same conclusion applies if the score is first averaged over additional variables while retaining $\mathcal R_k$, with norms and trials taken on the resulting marginal.

This includes full heat-bath trials $H f$ for any $f$ supported on the union of both seam slabs through depth $w<k$, in the [slab convention](WILSON_FIXED_SLAB_TRIALS.md#1-the-obstruction). Indeed the updated links with nonzero terms are all outside $\mathcal R_k$. It allows joint dependence on the two slabs. For $H(H+2\eta)f$ take $k>w+1$. The same reasoning applies to sums of conditional differences or smooth divergence terms updating only omitted links. In particular both absolute tolerances of the midpoint trial and the earlier shifted residual tolerance fail in this range.

At fixed $0<b\le3/4$, the [construction](WILSON_MIDPOINT_TRIALS.md#5-consequences-for-thickness) and (2) give matching logarithmic **orders** for the necessary and sufficient time depth for the unshifted, absolute-residual test. Section 7 gives a stronger lower bound in that range. These results concern a method of proof. They do not assert a physical correlation length growing with the volume.

## 2. A bounded reading that works also at large $b$

Use coordinates $(t,x,y,z)$. At fixed $y,z$ let $\theta_j(t)\in[0,\pi]$ be the class angle of a $yz$ plaquette at $x=j$, so its half trace is $\cos\theta_j(t)$. Take
$$
 \begin{split}
    m&=\max(1,\lfloor\sqrt b\rfloor),\qquad
    A_j(t)=(\cos(m\theta_j(t)),\sin(m\theta_j(t))),\\
    D_j(t)&=A_{j+1}(t)-A_j(t),\qquad
    B_l(t)=N^{-1}\sum_{j\bmod N} D_j(t)\cdot D_j(t+l).
 \end{split}                                                        \tag{3}
$$
No derivative of a class angle at the two poles is needed. All functions are bounded and Lipschitz at each fixed $b$. The two plaquettes in a difference use disjoint sets of four links. The angular frequency prevents the signal from vanishing on increasingly flat plaquettes.

We will use the following one-tick inequality in the homogeneous model. Reflect in the middle of a temporal bond and the opposite bond, writing $\Theta$ for this reflection. Let $u\ge0$ be any bounded reading strictly inside one half, omitting the two boundary spatial slices of that half and all crossing links. Then
$$
  \mathbb E\big[u\,\Theta u\ D_j(0)\cdot D_j(1)\big]
                          \ \ge\ a\,\mathbb E[u\,\Theta u],         \tag{4}
$$
where the first mirror is between $0,1$. One may take
$$
         a=\frac{\exp[-400-40/b_*]}{137},\qquad
                               \rho=a/8 .
$$
Here and below the weights in (4) are gauge invariant. The constant is deliberately conservative. The inequality holds for every homogeneous even time circumference at least six and the usual nondegenerate spatial periods.

### A variance estimate on one sphere

For $z\in S^3$ distributed with density proportional to $e^{h\cdot z}$, let $\theta$ be the geodesic distance to any fixed pole and $r=|h|$. Then
$$
       1-|\mathbb E e^{im\theta}|^2\ \ge\
                       \frac{m^2}{m^2+4+3r}.                       \tag{5}
$$
To see this write $z=(\cos\theta,\omega\sin\theta)$ in coordinates about the pole. With the angular density proportional to $\sin^2\theta\,e^{h\cdot z}$ relative to $d\theta\,d\omega$, the log derivative $S$ in $\theta$ has mean zero and
$$
           \mathbb E S^2=2\mathbb E\csc^2\theta+\mathbb E h\cdot z .
$$
The boundary terms vanish, including those with one derivative of the density. To bound $\mathbb E\csc^2\theta$, replace the exponential by $\cosh(h\cdot z)$ using antipodal symmetry. Its integral against $\csc^2\theta$ is largest with the tilt along the pole. Indeed the superlevel sets of both factors are pairs of antipodal caps. For parallel axes they are nested and each intersection has the maximum possible area. Integrate the levels, with truncation if necessary. In the aligned case integration of the derivative of $\sin\theta\cos\theta\, e^{r\cos\theta}$ gives $\mathbb E\cot^2\theta=1+r\,\mathbb E\cos\theta\le1+r$. Thus $\mathbb E S^2\le4+3r$. Pair $S$ with the centered exponential and integrate by parts. Cauchy gives $m^2|\mathbb E e^{im\theta}|^2\le (4+3r)(1-|\mathbb E e^{im\theta}|^2)$.

### Splitting the mirror

Fix all temporal links on the two crossing steps to identity. They form a forest and the readings used here are gauge invariant. Split every crossing factor except the eight at the selected plaquette links into two positive weights with a shared standard Gaussian $g\in\mathbb R^4$ per factor, using
$$
        e^{b x\cdot y}=e^{-b}\mathbb E_g
                         e^{\sqrt b\,g\cdot x}e^{\sqrt b\,g\cdot y}.
$$
At fixed Gaussians integrate out the two interiors separately, including $u$ and its reflection. The same nonnegative function $\alpha$ of the eight unsplit spins is obtained on each side. The denominator of (4) is proportional at this conditioning to $\langle\alpha,K\alpha\rangle$, where $K$ is the product of eight **normalized** single-spin convolutions with kernel proportional to $e^{b x\cdot y}$. The numerator is proportional with the same factor to $\langle f\alpha,K(f\alpha)\rangle$ with $f=D_j$ vector valued. Zero weights can be omitted. The single-spin conditional dependence of $\alpha$ is a nonnegative mixture of exponentials with fields of norm at most $5b$. Each unsplit spin has only its other five incident plaquettes, and neither the inserted weight nor the other Gaussians use it.

In $\alpha^2$ the fields have norm at most $10b$. Fixing seven spins leaves the relevant plaquette angle equal to the distance to some pole by quaternion isometries. Apply (5) inside the mixture, since the squared distance to the other unit vector dominates the variance after averaging. In particular
$$
   \|f\alpha\|^2\ge v\|\alpha\|^2,\qquad
        v=\frac{m^2}{m^2+4+30b}\ge1/137 .
$$
For $b\ge1$ use $m^2\ge b/4$, and below one use $m=1$. The spherical Laplacian with nonpositive spectrum satisfies $\Delta\alpha\ge-120b\alpha$ by differentiating each exponential in its slot. Each of the eight squared gradient norms of $f$ is at most $m^2$ almost everywhere. Integration by parts on the eight spheres gives
$$
 \|\nabla(f\alpha)\|^2
     =\int \alpha^2|\nabla f|^2-\int |f|^2\alpha\Delta\alpha
      \le [8(m^2+4+30b)+120b]\|f\alpha\|^2
      \le(40+368b)\|f\alpha\|^2 .                                    \tag{6}
$$
The identity holds for Lipschitz $f$ by approximation. All gradients in it sum over slots and output components.

On spherical degree $l$ one factor of $K$ has eigenvalue $I_{l+1}(b)/I_1(b)$, by expanding the zonal exponential on $S^3$ in the characters $\sin((l+1)\theta)/\sin\theta$. For $j\ge1$,
$$
    r_j=I_{j+1}/I_j=(2(j+1)/b+r_{j+1})^{-1}
               \ge e^{-\operatorname{arsinh}((j+1)/b)}
               \ge e^{-(j+1)/b}.
$$
Indeed $r_j$ is the mean coordinate on the tilted sphere $S^{2j+1}$, by differentiating its partition integral. On the absolute coordinate $t$ this mean is the expectation of the increasing function $t\tanh(bt)$. Passing to $j+1$ tilts the absolute-coordinate density by $1-t^2$, so $r_{j+1}\le r_j$. Solve the resulting quadratic inequality. Multiplication gives $K\ge e^{\Delta/b}$ in quadratic form order since the degree eigenvalue of $-\Delta$ is $l(l+2)$ and $\sum_{j=1}^l(j+1)=l(l+3)/2\le l(l+2)$. Jensen in the spectral probability of $f\alpha$ and (6) give
$$
   \langle f\alpha,K(f\alpha)\rangle
     \ge e^{-368-40/b}\|f\alpha\|^2
     \ge a\|\alpha\|^2\ge a\langle\alpha,K\alpha\rangle .
$$
Integrate over the Gaussians to obtain (4).

## 3. A time shift estimate with the normalization kept

Let $\nu$ be the homogeneous Wilson integral on the **cube** with time $N$, divided by $Z(N/2;N,N,N)^2$. Its total mass $\mathcal P=Z(N;N,N,N)/Z(N/2;N,N,N)^2$ is at most one. We never need to divide by a lower bound on $\mathcal P$. All constants denoted $C$ below are numerical. For $1\le d\le N/1000$ and $|q|\le 20d$ we claim
$$
           \|B_d(q)-B_d(0)\|_{L^2(\nu)}
                  \le C\sqrt{d\log N/N}=:\epsilon .                  \tag{7}
$$

Here are the details on diagonal transfers, following the [two-clock construction](WILSON_PLAQUETTE_COLLECTIVE.md#3-separate-derivative-bounds-in-the-two-diagonal-clocks). In the $t,x$ plane let $v_\pm=e_t\pm e_x$ and use height $t\pm x$. A wall carries the transverse links and an auxiliary Gaussian on each chord splitting an in-plane plaquette across its middle height. The split is the displayed Gaussian identity of §2 with $x,y$ replaced by the two parallel directed paths around that face. Orient the chord within the wall. The other plaquettes are in a unit strip or on a wall. Split wall weights in halves. Reflection interchanges two adjacent strip kernels as adjoints, fixing the chord variables. After identifying walls two heights apart by $v_\pm$, the product is a positive semidefinite operator $K$ with nonnegative kernel. The strip kernels are Hilbert–Schmidt by Gaussian integrability. Along the transverse direction the period is $N v_\mp$. Closing the $N/2$ steps on the cube inserts a transverse shift commuting with $K$. Removing it in a **bound** gives
$$
       \operatorname{Tr}K^{N/2}
          \le Z(N/2;2N,N,N)\le Z(N/2;N,N,N)^2.                     \tag{8}
$$
Indeed the relaxed periods $(N/2)v_\pm,Nv_\mp$ also have generators $(N/2)v_\pm,2N e_x$ up to signs. Read them in ordinary time and drop the spatial shift by positivity. Then use the power-sum inequality in direction $x$. Thus diagonal estimates here are available with exactly the stated normalization, even if a rectangular pressure ratio with denominator $Z(N;N,N,N)$ is large.

For the mark $D_j(t)\cdot D_j(t+d)$, of absolute value at most four, consider its two-point integral at displacement $(u,r)$. Use $R=\operatorname{dist}(r,N\mathbb Z)$. If $R>200d$ and $|u|\le 25d$, a single displacement of the second mark by either $v_\pm$ changes the integral by at most $C/R$. Indeed both diagonal height separations are at least $R-25d$ modulo $N$. Enclose the marks in even-height blocks of equal width $w\le d+5$ transfer steps, with any necessary parity adjustment inside the blocks. Their kernels $A,B$ are dominated pointwise in modulus by $4K^w$. The two free gaps $i,j$ in the trace are at least $R/4$ steps for either clock and $i+j+2w=N/2$. The displacement changes them by $+1,-1$ and preserves both block kernels in the wall coordinates. A shift on closing stays unitary.

In a simultaneous eigenbasis of $K$ and the closing shift the change inserts a factor $z-1$ or its reverse with $z$ the ratio of two positive eigenvalues. Null eigenvalues drop out. For $p=\lfloor R/8\rfloor$ use
$$
                 |z-1|\le(z^p+z^{-p})/p .
$$
For each shifted pair of gaps $i',j'>0$ use Cauchy on the absolute matrix entries in the trace. The squared factors are of the form $\operatorname{Tr}(K^{i'}A K^{j'}A^*)$ and the reverse for $B$. Pointwise domination bounds each by $16\operatorname{Tr}K^{N/2}$, which proves the estimate by (8).

For nonnegative even $q\le24d$, decompose $q e_t$ into $q/2$ successive pairs $v_+,v_-$. All intermediate spatial separations change by at most one. For $R>201d$ this gives $Cd/R$ for the difference from lag zero. For smaller $R$ use the fixed bound on the marks. Average over $r$ and use translation invariance to get the square of (7). Negative shifts have the same norm. For an odd $q>0$ use also the following fact. The correlation $\int B_d(0) B_d(u)\,d\nu$ is nonincreasing for $d\le u\le N/2$. Indeed the ordinary width-$d$ insertion for $B_d$ is self-adjoint by reflection. At separated times the correlation is a sum of squared matrix entries times $\lambda_i^{u-d}\lambda_j^{N-u-d}$ with the corresponding normalization. Pair $i,j$ and use symmetry and convexity. Equivalently factor the insertion as a sum of multiplication operators flanking the ordinary transfer power. So the norm of a shift difference at $q+2d$ is at most that at $q+2d+1$. Use the triangle inequality and the even shift $2d$ to conclude (7).

## 4. A lower tail estimate by reflection

We show
$$
       \nu\{B_d(0)\le \rho^d\}
               \le C\,\rho^{-2d}\sqrt{d\log N/N} .                   \tag{9}
$$
This gives a statement about typical correlations, even if spatial averages have large variances because of a mixture of states. For $\phi$ equal to one below $\rho^d$, zero above $2\rho^d$ and linear between, put $W=\phi(B_d(0))^2$, $M=\int W\,d\nu$, $c_l=\int W B_l(0)\,d\nu$.

For each of the time reflections used below, with mirror at $r/2$ for $1\le r\le d$, replace $W$ by $u\Theta u$, where $u=\phi(B_d(5d))$. The reflected factor reads $B_d(r-6d)$ by reversing the two ends. Thus the $L^1(\nu)$ error is at most $2\rho^{-d}\epsilon$ by (7), since the mass is at most one. The replacement is supported strictly away from both mirrors, with one factor on each side.

First take $r=1$. Apply (4) for each $j$ and restore the weight, to obtain $c_1\ge a M-C\rho^{-d}\epsilon$. Also $c_0\le4M$. For $0\le l\le d-2$ take $r=l+2$. Reflect the vector
$$
                D_j(0)-\rho D_j(1)
$$
about $r/2$ and apply reflection positivity with the weight $u\Theta u$, putting the proper factor on each side. Site mirrors condition on the two fixed spatial cuts. Bond mirrors use the Gaussian split of §2 on every crossing slot. The resulting nonnegative pairing, averaged over $j$, uses
$$
         B_{l+2}(0)-\rho B_{l+1}(0)-\rho B_{l+1}(1)+\rho^2 B_l(1).
$$
For the terms starting at one, translate the entire integral by one site in time after restoring $W$. Translating $W$ costs at most $2\rho^{-d}\epsilon$ in $L^1(\nu)$ by (7). Hence
$$
        c_{l+2}-2\rho c_{l+1}+\rho^2 c_l\ge-C\rho^{-d}\epsilon .
$$
Iterate on $c_{l+1}-\rho c_l$. Its initial lower bound is $4\rho M-C\rho^{-d}\epsilon$. A second geometric summation, using $c_0\ge0$ and $\rho\le1/2$, gives
$$
                 c_d\ge4\rho^d M-C'\rho^{-d}\epsilon .
$$
The support of $W$ gives $c_d\le2\rho^d M$. This proves (9). Neither reflection with a nonlocal weight crossing a mirror nor concentration from a thermodynamic uniqueness assumption was used.

## 5. Independent sides

For either product law $p^\circ(x,y)=\pi(x)\tau(y)$ of §1, $x,y$ denote all retained data on the first and second intervals. At $s=0$ this is a product because both missing crossing steps have zero coefficient. Let $B(x,y)$ be (3) pairing the **last** slice of $x$ and **first** slice of $y$. Then
$$
                \mathbb E_{p^\circ} B(x,y)^2\le C/N .               \tag{10}
$$
To verify it for each interval separately, use the spatial direction $x$ of (3) as clock in the original model generating its marginal. The weakened steps are invariant in this direction. The positive transfer follows from the usual convolution and gauge projection also when a coupling vanishes. Each component of $A$ uses a single spatial-clock cut. For its uncentered autocorrelation $g(j)$, the sequence $g(0),\ldots,g(N)$ is convex. This follows from the nonnegative transfer eigenvalues and squared insertion coefficients, also at the endpoints with the null space retained. Therefore for each component the autocorrelations of the differences $D$ are nonpositive except at the origin and sum to zero, bounding their absolute sum by twice the variance. For distinct components Cauchy on the two insertion matrices gives the same absolute summability. In detail at $1\le j<N$ the second difference has common nonnegative weights
$$
                  (\lambda_i-\lambda_l)^2
                           \lambda_i^{j-1}\lambda_l^{N-j-1}
$$
up to normalization. Bound the mixed product by the mean of the two squared entries. The origin is bounded directly. Independence between intervals and summation over the line prove (10).

## 6. Joining four intervals

Let $E$ be the condition $B(x,y)\le\rho^d$ and $U$ the integral operator with kernel $\sqrt{p_1(x,y)}\,\mathbf1_E(x,y)$. By (10) and Cauchy,
$$
  \int\sqrt{p^\circ p_1}
       \le C N^{-1/2}\rho^{-d}+\langle\sqrt\pi,U\sqrt\tau\rangle
       \le C N^{-1/2}\rho^{-d}+
                              (\operatorname{Tr}((UU^*)^2))^{1/4},     \tag{11}
$$
where the trace is of the operator square. Expand the latter on $x_1,x_2,y_1,y_2$ with $E$ imposed on all four pairs. Its integrand on that event is the geometric mean of the two densities obtained by crossing **one** of the two omitted passages in the two replicas, with the original normalizer $Z(N/2;N,N,N)^2$ in each.

Indeed, in $p_1(x,y)$ the two internal interval weights multiply one kernel from the end of $x$ to the beginning of $y$ and one from the end of $y$ to the beginning of $x$. Each kernel is the usual width-$d$ transfer integral, with static endpoint weights split consistently. The four square roots in the trace use each possible pair once in each direction. Multiplying the two single-crossing densities uses exactly the same kernels and the squared internal weights. In either single crossing the four intervals form one homogeneous periodic path of length $N$. Its integral with this normalizer is precisely the mass of $\nu$. All four conditions include at least one actual consecutive pair across the specified width-$d$ gap, regardless of the choice of crossing. Thus by Cauchy and (9),
$$
        \operatorname{Tr}\big((UU^*)^2\big)
                     \le C\rho^{-2d}\sqrt{d\log N/N}.                \tag{12}
$$
The proof never needed a spectral estimate or a purity lower bound to compare the two volumes. The factors in (8) and (12) cancel with the choice of normalization.

For example, take $c_*=1/(16\log(1/\rho))$. Then $d=2k+1$ and $\rho^{-2d}\le\rho^{-2}N^{1/4}$ for $k\le c_*\log N$. Equations (11)–(12) prove (2). The constants here are suited to an asymptotic obstruction. No useful minimum size at phenomenological couplings is claimed.

One can also separate the homogeneous joint law from **every** product at once. If $s$ is the top singular value of the positive kernel $K(x,y)=\sqrt{p_1(x,y)}$, take nonnegative unit singular functions $f,g$. Cauchy gives $s f\le\sqrt{p_{1,X}}$ and $s g\le\sqrt{p_{1,Y}}$ pointwise almost everywhere. Consequently $s^3\le\langle\sqrt{p_{1,X}},K\sqrt{p_{1,Y}}\rangle=o(1)$ by the second product choice in (10). Every product affinity is bounded by $s$. This also proves vanishing of the trace in (12) without the indicators, since the sum of squared singular values is one.

## 7. A stronger bound when the heat-bath gap is available

For $0<b\le3/4$, use the rate-one [gap $\gamma=0.012$](WILSON_UNEQUAL_LINKS.md#1-result) uniformly in $s$. Average the same $B(x,y)$ over all $N^2$ spectator positions $y,z$ as well, calling the result $\bar B$. Then $\mathbb E_0\bar B=0$. In the original homogeneous period $2L$, (4) with $u=1$ and ordinary reflection positivity give $\mathbb E_1\bar B\ge4\rho^d$. Use the recurrence of §4 with $W=1$ and no errors, or log convexity. Here $d\le L-1$ suffices.

A link enters at most four of the $V$ summands of $\bar B$ and only the two spatial slices are read. A summand has absolute value at most four. Thus $\mathcal D_s(\bar B)\le 6V(16/V)^2\le 2048/V$ by comparison with the summands omitting that link. The heat-bath gap bounds the variance by $2048/(\gamma V)$. Integrate $\partial_s\mathbb E_s\bar B=\langle X_s-R_s,\bar B-\mathbb E_s\bar B\rangle_s$ and use Cauchy to conclude
$$
      \boxed{\displaystyle\int_0^1\|X_s-R_s\|^2\,ds
                         \ \ge\ \gamma V\,\rho^{2d}/128 .}            \tag{13}
$$
This gives logarithmic necessary depth even for a fixed polynomial saving relative to $V$ in this range. For growing $b$ the unconditional conclusion is (2), with no such heat-bath input.

## 8. Checks

The [exact replay](scripts/wilson_midpoint_trials.py) enumerates 27,268 assignments of the four retained endpoint pairs for positive binary and ternary transfer kernels. It checks the pointwise product identity, total masses, and the inclusion of the four-pair event in the actual gap event by tracing one marked passage. The [record](data/wilson_midpoint_trials.json) contains both odd and even passage lengths. The [Lean checks](UnifiedTheory/Audit/WilsonMidpoint.lean) include the inequality following the angular integration by parts, the error recurrence and the final scalar estimates. The group integration, diagonal transfer and limit arguments remain analytic.

