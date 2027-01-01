# Why a fixed clock cannot pass the rectangle test at weak bare coupling

1 January 2027 · Analytic derivation for review · [Larger rectangle threshold](WILSON_PACE.md) · [Finite calculation](WILSON_ROW_CUTOFF.md) · [Related one-tick count](WILSON_NEUTRAL_EXTENSION.md)

**Result.** For the defining $SU(2)$ action, at fixed spatial side and fixed time the purity of the original Wilson transfer tends to zero at order $(1+b)^{-3/2}/\log(2+b)$ as the plaquette price coefficient $b$ tends to infinity. In the flexible rectangle test, any successful clock must grow at least as a constant times $(\log b)^{1/4}$. This excludes a bounded number of time ticks. It leaves the physically relevant range up to order $D$ open.

The [eight-sector argument](WILSON_TWISTED_CLOCK.md) investigates the larger range $L\le c b^{1/7}$ by a different comparison.

## 1. Estimates at finite size

Use all sectors, probability Haar and the price $p(U)=1-\operatorname{Re}U=|1-U|^2/2$ on unit quaternions. Let $L\ge3$, $S=L^3$, $t\ge1$ integer and
$$
 w(b)=\int e^{-bp(U)}\,dU,\quad
 Z_t=w(b)^{-3St}Z_b(L,L,L,t),\quad
 G(b)=(1+b)^{3/2}\log(2+b).
$$
The normalized kinetic convolution is a positive semidefinite Markov contraction by the exponential series. Spatial half-weights and gauge projection are contractions too. The [ordinary transfer](WILSON_CYLINDER_ROW.md) $T$ with this kinetic normalization is positive semidefinite of norm at most one. Its continuous positive definite kernel on a compact space has finite trace equal to the diagonal integral, also seen by summing the positive terms in the monomial expansion. Thus $Z_t=\operatorname{Tr}T^t$ including $t=1$, with a single wrap link at each spatial vertex in that case. For a universal $C$,
$$
             e^{-CSt}G(b)\le Z_t\le Z_1\le e^{CS}G(b).              \tag{1}
$$
Here and below constants may be enlarged by fixed factors. The factor $w(b)\asymp(1+b)^{-3/2}$ follows by integrating $e^{-bu}\sqrt{u(2-u)}$ on $[0,2]$. A ball of chord radius $c(1+b)^{-1/2}$ has Haar mass comparable to $w(b)$ for every fixed $0<c<1$.

## 2. Four root holonomies

For four independent Haar quaternions $A_i$ let $x_i=\operatorname{Im}A_i$. The identity
$$
                  p([A_i,A_j])=2|x_i\times x_j|^2
$$
follows by comparing $A_iA_j$ with $A_jA_i$. Let $F$ be the sum of the six commutator prices. For any fixed small $c>0$,
$$
 \Pr(F\le c/(1+b))\ \gtrsim_c\ (1+b)^{-3}\log(2+b),\qquad
 \mathbb E e^{-B F}\ \lesssim\ (1+B)^{-3}\log(2+B).                 \tag{2}
$$
Indeed the imaginary radii have density proportional to $r^2/\sqrt{1-r^2}$, independently of uniform directions. For the upper bound, take $r$ largest and retain the three pairings with this index. At another radius $s\le r$ the angular average is at most $C/(1+B r^2s^2)$ by integrating in the uniform cosine variable and using $1-z^2\ge1-|z|$. After radial integration up to $r$ this is bounded by $C\min(r^3,1/(Br))$ since $\arcsin r\le\pi r/2$. Integrate the cube against the largest-radius density. Splitting at $B^{-1/4}$ for $B\ge16$ gives $O(B^{-3}\log(2+B))$.

For the lower bound take the first radius $r$ between $b^{-1/4}$ and $1/2$ for sufficiently large $b$. Each other radius lies in $[r/2,r]$ and its direction in a cap of angular radius $\eta/(\sqrt b\,r^2)$ about the first direction. With $\eta>0$ sufficiently small all six commutators obey the required total bound. Each restriction has probability at least $c_\eta/(br)$, and the remaining integral contains $c_\eta b^{-3}\int dr/r$. Bounded coefficients are covered by a fixed small neighborhood of the identity.

## 3. Upper bound on the diagonal integral

Use coordinates $x,y,z$ on the spatial cube. Fix an open spanning tree by setting the nonwrapping $x$ links on every line to one, the nonwrapping $y$ links at $x=0$ to one, and the nonwrapping $z$ links at $x=y=0$ to one. This gauge fixing is measure preserving on the remaining Haar links by integrating successive vertex gauges from the root. At $t=1$ keep the three wrapping links on the coordinate axes and the temporal loop at the origin as the four root holonomies. All remaining $3S-3$ links can be replaced by plaquette variables, each using just one fresh link when the preceding ones are known.

1. At $x=0$, the nonwrapping-$y$ faces in $yz$ determine every $z$ link for $y>0$, including wraps. Starting at $z=0$ the wrapping-$y$ faces with nonwrapping $z$ determine the remaining $y$ wraps in this plane.
2. March outwards in $x$. The nonwrapping-$x$ faces in $xy,xz$ determine the $y,z$ links in all subsequent planes, wraps included.
3. The wrapping-$x$ faces along a spanning tree of the transverse plane determine the $x$ wraps from their root.
4. Temporal faces along the original spatial tree determine all remaining temporal loops from the root loop.

The first three steps use $(L^2-1)+2L^2(L-1)+(L^2-1)=2S-2$ faces. Each fresh-link map is a left and right translation, possibly with inversion. Consequently the selected plaquettes and four holonomies have product Haar under the unweighted law.

Split the weight into two equal factors. In the first retain just those $3S-3$ plaquettes. In the second use the six coordinate planes through the root. The boundary of the unwrapped rectangle for each pair is their commutator, expressible as a product of conjugates of the inside plaquettes by adding faces one at a time. This also holds across a side of length one. The chord triangle inequality and Cauchy–Schwarz cost at most $L^2$ times the price sum on each plane. The six lists are disjoint by orientation. Hence
$$
 Z_1\le w(b)^{-3S} w(b/2)^{3S-3}\,
                \mathbb E e^{-bF/(2L^2)}\le e^{CS}G(b).
$$
Use (2), $w(b/2)/w(b)\le C$ and absorb the polynomial $L^6$ into $e^{CS}$.

## 4. Lower bound on arbitrary rings

On the four-torus choose a tree of nonwrapping links that contains the four open root axes. Those axes form a tree and can be extended inside the open box. After fixing it to the identity, $3St+1$ free Haar links remain, including four root wraps $A_i$. Require the event in (2). For every other free link take a ball of radius $c'(1+b)^{-1/2}$ about one if nonwrapping and about $A_i$ if wrapping direction $i$.

In the centered configuration a plaquette is the identity or a commutator of two wraps up to inversion or conjugation. Perturbing its four factors changes the chord by at most $4c'(1+b)^{-1/2}$. Thus the full weight is at least $e^{-CSt}$. The $3St-3$ ball restrictions cost at most a factor $(c'' w(b))^{3St-3}$ in the lower bound. Including normalization, the resulting lower bound is
$$
        Z_t\ge e^{-CSt}w(b)^{-3}(1+b)^{-3}\log(2+b),
$$
which proves (1).

## 5. Consequences and limits

For $K(t)=2\log Z_t-\log Z_{2t}$ one has $K(t)\ge\log Z_t$ since $T$ is a contraction. Also $K(t)\le K(1)$ by convexity of the log power sum, since the increment on $[t,t+1]$ is bounded by either unit increment on $[2t,2t+2]$. Apply (1) at $1,2,t$ to get
$$
       \log G(b)-CSt\ \le K(t)\ \le\log G(b)+CS .                  \tag{3}
$$
The per-tick normalization cancels. In particular for $L=4m$, $t=2m$, $St=128m^4$ and $K(t)=\ell(m)$. A subsequence with $b\to\infty$ and $m=o((\log b)^{1/4})$ has $\ell(m)\to\infty$. It cannot witness the [starting inequality](WILSON_PACE.md).

For completeness (1) also identifies the coefficient dependence of the required spectral count at fixed $L,t$. If $\lambda_i$ are decreasing eigenvalues, then $\lambda_{r+1}\le Z_1/r$ and
$$
              \sum_{i>r}\lambda_i^t\le Z_1 (Z_1/r)^{t-1}.
$$
At $t\ge2$ the first $\lceil e^{C'S}G(b)\epsilon^{-1/(t-1)}\rceil$ eigenvalues suffice for a relative error $\epsilon$. Conversely, since each $\lambda_i^t\le1$, keeping half the trace takes at least $\tfrac12 e^{-CSt}G(b)$ terms. At large spatial volume these constants are too far apart to control the first excited energy. This statement counts exact eigenstates and supplies no efficient algorithm for finding them.
