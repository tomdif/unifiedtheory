# A pressure-free estimate for the positive part of the Wilson three-reading defect

[Three-reading theorem](WILSON_THREE_READINGS.md) · [Chamber inputs](WILSON_SHIFT_CELLS.md#2-audit-of-the-continuum-inputs) · [Earlier estimate with a pressure hypothesis](WILSON_MOMENTUM_UPPER.md#5-the-energy-weighted-density-at-all-spatial-momenta)

This is an analytic argument on the accepted construction, for review. It has no Lean verification. It uses the continuum chamber and actor interfaces. It does not require an earlier-clock pressure bound. The price is that it works on fixed separated registered probes and their ordered limits, without a supremum over arbitrary lattice readings.

## 1. Result

Fix a finite complex combination $A$ of independently compactly smeared primary words in the positive-time slab $(0,w)$ for an integer $w>0$. Keep margins, mutually separated supports within each word and bounded spatial support. Such vectors span densely in the unselected chamber by separated continuity. Let
$$
  C_A(n)=S((\Theta A)\tau_n A),\quad
  D_A(n)=C_A(n)-C_A(n+1)=\int e^{-nE}(1-e^{-E})\,d\mu_A(E,k).
$$
Here $\mu_A$ is the joint energy and spatial momentum measure of the reflected vector. Keep all stationary contributions in $\mu_A$.

On the actual Wilson reference cubes use the same retained extraction, period $P$, ticks per physical unit $D$ and bare coefficient. Put $L=PD$. With the notation in §2 the positive thermal contribution to the defect is
$$
 B_{D,P}(q,n)=
 \sum_{i,j:\ q<r_{ij}<1} x_{ij}\,r_{ij}^n(1-r_{ij})(r_{ij}-q).
$$
For every such fixed $A$ there is $K_A<\infty$ such that, **uniformly** over $0<q<1$, $n=0,1,\ldots$,
$$
 \boxed{\quad B_{D,P}(q,n)\le K_A\min\left((1-q)^4,\,
                 \frac{1-q}{(1+n)^3}\right)+o_{\rm ord}(1).\quad}       \tag{1}
$$
The error tends to zero first in the ordered upper limit, mesh before period. In a physical triple with all placements fitting the ring, the signed defect is at most $B_{D,P}(q,n)$. Equation (1) does not make the defect nonpositive at any fixed $q<1$.

The main ingredient is a quadratic low-energy bound for the **Euclidean** word itself. Section 3 uses the three delays and the reversed adjoint word to obtain it. Section 4 gives an analytic spatial momentum density for a different strictly positive energy weight. In both arguments the order of limits is important. We use a continuum cone for the limiting chamber vectors. The individual finite thermal differences are signed and need not satisfy the cone.

## 2. The thermal lists and physical interfaces

Let $Q$ be the ordinary transfer in Perron units and $F$ the insertion matrix for $A$ normalized like $Q^{wD}$, with the bottom endpoint as row. On the positive list of eigenvalues $\lambda_i$ set
$$
 x_{ij}=\frac{\lambda_j^{L-2wD}|F_{ij}|^2}{\operatorname{Tr}Q^L},
 \qquad r_{ij}=(\lambda_i/\lambda_j)^D.
$$
The collars eliminate kernel rows and columns. For fixed $n$ and $P>2w+n$, the ordinary reflected reading is exactly $\sum x_{ij}r_{ij}^n$ by the trace of $F^*Q^{nD}FQ^{L-(2w+n)D}$. Each side of the reflection uses independent smearing variables. This is the [ordinary cutting convention](WILSON_CONTINUUM_BRIDGE.md#3-one-time-inequality-from-separated-tests). At finite cutoff all three moments can be approximated simultaneously by a finite list since these are convergent sums of nonnegative terms.

For fixed integers $n\ge0$ the moments converge to $C_A(n)$ by the separated tests in the same unselected hierarchy. Thus $\sum x_{ij}\delta_{r_{ij}}$ converges weakly in the ordered sense to the law of $r=e^{-E}$ under $\mu_A$. Indeed on a putative violating sequence one may select successes for convergence of the first successively many moments. The first moment gives tightness, the next higher moment gives uniform integrability of each moment, and boundedness of all limiting moments by $C_A(0)$ confines every limit to $[0,1]$. Polynomial approximation identifies it. This is the [moment argument](WILSON_THERMAL_HOLE.md#3-direct-convergence-of-a-joint-spectral-test) with spatial displacement zero. No diagonal point convergence is needed.

Replacing $B_{D,P}$ by its limiting integral costs $o_{\rm ord}(1)$ uniformly in $n,q$. The continuous functions $r^n(1-r)_+(r-q)_+$ on $[0,\infty)$ are precompact in uniform norm. Each fixed $n$ gives a compact family on allowing $q\in[0,1]$ and the suprema tend uniformly to zero as $n\to\infty$. Use a finite net and bounded total mass. The unrestricted list at $r>1$ was used in deriving the convergence.

For the continuum input we use the [phase integration argument](WILSON_SHIFT_CELLS.md#5-why-almost-every-cell-carries-a-signal). The ordered hierarchy supplies Euclidean signed coordinate covariance, permutation symmetry, reflected positivity and the ordinary chamber. The whole-word character identity and the ground average give the phase average of each separated pair, including spatial displacements and integer time delays. The onto isometries of `EveryPhase.reaches`, the attachment spatial translation identities and the heat pairing identify the phase chamber measures with physical actor measures. Fourier uniqueness and polynomial approximation in $e^{-E}$ identify the joint measures. Consequently $|k|\le E$ in $\mu_A$ and for every other compact future word vector. Density gives the same support for the chamber joint PVM. Signed axis interchange gives this statement for every coordinate used as time. These are inputs from the construction and the [corresponding source audit](WILSON_SHIFT_CELLS.md#2-audit-of-the-continuum-inputs). No additional claim of formal composition is made here.

## 3. Three times and the reversed slab

Define $\check A=\tau_w\Theta A$, still in $(0,w)$, and
$$
 F_A(s,x)=S((\Theta A)\tau_{(s,x)}A),\qquad
 F_{\check A}(s,-x)=F_A(-2w-s,x).
$$
The latter identity follows by translating and permuting the two groups wherever separated. Write
$$
 p(r)=(1-r)+(w+\tfrac12)(1-r)^2=\sum_{j=0}^2 c_jr^j,\qquad
 K(x)=\sum_{j=0}^2 c_j\big(F_A(j,x)+F_{\check A}(j,-x)\big).
$$
As $p(r)\ge1-r$ on $[0,1]$, $K$ is the Fourier transform of a positive spatial measure dominating the projection of $(1-e^{-E})\,d\mu_A$. Both the constant and the quadratic moments vanish in the centered delays,
$$
                   \sum c_j=0,\qquad \sum c_j(w+j)^2=0 .
$$
The reversal kills the odd moments. This is the cancellation used for bounded local parities in the [earlier momentum calculation](WILSON_MOMENTUM_UPPER.md). Here the chamber cone gives a direct proof for the registered probes without the pressure hypothesis of that calculation.

In fact put $R=\|x\|_\infty$ and use a maximizing spatial axis as time, directed toward the second group. For $R$ exceeding twice the fixed support diameter plus fixed collars, $G(t,x)=F_A(t-w,x)$ has a representation
$$
           \langle B,e^{-(R-c)H_b}U_b(y)U_b(t e_0)C\rangle               \tag{2}
$$
for **all real** $t$. The transverse separation $y$ may include a fixed offset. The two groups now lie in disjoint axial slabs. Translate each to the corresponding end of the free gap and reflect the first to obtain $B$. The norms and $c$ are bounded by constants depending only on the templates, allowing finitely many choices of directed axis. The direction $e_0$ of the old time is now spatial. No original-time overlap at $|t|<w$ affects this construction. For small $R$ use only the six separated pairings defining $K$ and contractivity.

The fourth derivative of (2) is bounded by $\|B\|\|C\|\sup_{E\ge0} E^4 e^{-(R-c)E}$ by the cone in the new clock. Taylor's formula at zero with the cancellations gives $|K(x)|\le C_A'(1+R)^{-4}$. Thus its positive Fourier measure has a bounded continuous density. This gives
$$
   \int_{k\in B}(1-e^{-E})\,d\mu_A\le C_A' |B|,\qquad
   \mu_A(0<E\le u)\le C_A'' u^2\quad(0<u\le1).                    \tag{3}
$$
For the second estimate integrate $2/|k|$ over the ball of radius $u$, since on the indicated energies $1-e^{-E}\ge E/2\ge|k|/2$. The spatial origin is null for this weighted measure.

In finite volume the paired multiplier also has a useful sign. After swapping the indices for the reversed word, the coefficient at the same difference momentum is
$$
           p(r)+r^{P-2w}p(1/r)\ge0\qquad(P-2w\ge2).
$$
For $0<r\le1$ the linear terms combine into $(1-r)(1-r^{P-2w-1})$, and both squares are nonnegative. Exchange $r$ and $1/r$ for the other case. The uniform spatial decay proof above takes place **after** the ordered limits.

By (3), $D_A(n)=O_A((1+n)^{-3})$. For $n\ge1$, on $j/n<E\le(j+1)/n$ through energy one the contribution is at most a constant times $e^{-j}(j+1)^3/n^3$. The tail above one is exponentially small. This gives the second bound of (1). For $q\ge1/2$ the positive defect requires $0<E<-\log q\le2(1-q)$, and the multiplier is at most $(1-q)^2/4$. Apply (3), using total mass for $q<1/2$, to finish (1).

## 4. Analytic weighted spatial density by a continuous filter

There is a stronger momentum regularity statement. For every $a>0$ put
$$
 g_a(E)=\frac{E\exp(w(E-\sqrt{E^2+a^2}))}{(1+\sqrt{E^2+a^2})^4}.
$$
The spatial projection of
$$
    g_a(E)(d\mu_A(E,k)+d\mu_{\check A}(E,-k))
$$
has a density holomorphic for $\sum_j|\Im k_j|<a$. The weight is strictly positive at every $E>0$ and linear at zero. The paired sum is essential for this regularity claim.

To prove it put $h(z)=z\exp(-w\sqrt{z^2+a^2})/(1+\sqrt{z^2+a^2})^4$ on $\Re z>0$, using the square root with positive real part. Its boundary values are continuous, and
$$
          |h(z)|\le C_a(1+|z|)^{-3}e^{-w\Re z}.
$$
Indeed $\Re\sqrt{z^2+a^2}\ge\Re z$ follows by squaring and using $|z^2+a^2|\ge|z|^2-a^2$. Let $f(t)$ be the inverse Fourier transform of $h(i\omega)$ with synthesis $e^{it\omega}$. It is real. Shifting the contour to $\Re z=s>0$ gives $f(t)=0$ for $t<w$ on sending $s\to\infty$. The shift is justified by the displayed decay, moving off the boundary first by a limit. Moreover $f\in L^1$. To see this, integrate by parts once in $\omega$. The first derivative is $O(|\omega\mp a|^{-1/2})$ near either branch point and the second is $O(|\omega\mp a|^{-3/2})$. For $|t|\gg1$ the first derivative on neighborhoods of radius $1/|t|$ contributes $O(|t|^{-1/2})$ before the outside $1/|t|$ factor. Integrate by parts once more on the complement. The boundary values and integrated second derivative there cost $O(|t|^{1/2})$, including the integrable tails at infinity. This proves $f(t)=O(|t|^{-3/2})$. Fourier inversion on the shifted line yields
$$
                \int_w^\infty f(t)e^{-Et}dt=h(E)\qquad(E>0).
$$
It holds at zero by continuity. The even function $f(t)+f(-t)$ has Fourier transform $2\Re h(i\omega)$, zero on $|\omega|<a$ since the square root is real there.

The Fourier transform of the proposed spatial measure is
$$
       \int_w^\infty f(t)\,[F_A(t-w,x)+F_{\check A}(t-w,-x)]\,dt .
$$
For large $R$ this is the integral of (2) against $f(t)+f(-t)$ over the entire line. The filter discards $|k_0|<a$ for the transverse momentum in direction $e_0$. On the remaining spectrum $H_b\ge a$. The integral therefore has modulus at most $2\|f\|_1\|B\|\|C\|e^{-a(R-c)}$. Fourier inversion at complex spatial arguments proves the claim. This exponential estimate is set by the chosen frequency cutoff $a$. It is not an exponential decay estimate for the unfiltered time readings.

## 5. A sharp obstruction for this style of estimate

For every fixed $0<\beta<3$ and every tested $A$, one has arbitrarily large $n$ with
$$
               D_A(n+1)\le (1-\beta/n)D_A(n).
$$
Otherwise the positive tail would be bounded below by a constant times $n^{-\beta}$, by multiplying the inequalities and summing logarithms. This contradicts §3. If any $D_A(n)$ vanishes, all later ones vanish too. For fixed $q<1$ the missing result is much stronger. If the continuum measure charges $q<e^{-E}<1$, then its signed defect is positive for all sufficiently late $n$. Indeed a compact subinterval in that range contributes at least $c r_0^n$ for some $r_0>q$, against a negative part of order $q^n$. By positive-measure convergence, the required fixed-triple condition from [the three-reading theorem](WILSON_THREE_READINGS.md) is therefore equivalent here to vanishing of the limiting positive part already at $n=0$ for each probe. A small fixed uniform upper error does not suffice.

For scale comparison, take the massless free scalar with one insertion at positive Euclidean time $w/2$ and a real, smooth compact spatial smearing $b$ with nonzero integral. Its energy-momentum measure is proportional to
$$
       |\widehat b(k)|^2 e^{-w|k|}\frac{d^3k}{2|k|}
                     \,\delta_{|k|}(dE).
$$
It has low-energy density $c E+O(E^2)$ with $c>0$. It gives $D_A(n)\sim 2c/n^3$ and $D_A(n+1)/D_A(n)=1-3/n+o(1/n)$, by applying the same Laplace calculation to the extra difference. At $n=0$, the positive defect is asymptotic to $c(1-q)^4/12$ as $q\uparrow1$, by rescaling $E=(1-q)y$. This model also has the analytic density of §4. Indeed the $E$ factor cancels the shell denominator, leaving the analytic factors in $\sqrt{k\cdot k+a^2}$ and $\widehat b(k)\widehat b(-k)$. This is a sharpness example for the physical estimates, not a model of the Wilson trajectory. A new Wilson-specific bound excluding an entire interval of positive ratios remains necessary for this route.


## 6. An alternative test with a positive baseline decay rate

A discrete variant of the transverse filter gives a different target on the same Wilson readings. It tests long distances in a **nonzero** momentum band. Here no analytic continuation or assumption about density of words in a small region is needed.

Fix $0<a<b<c<\pi$ and any integer $J_0\ge1$. There are real even coefficients $d_j$ independent of the probe with
$$
     d_j=0\ (|j|<J_0),\qquad |d_j|\le C e^{-\gamma\sqrt{|j|}},
$$
for which
$$
          V_A(n)=\sum_{j\in\mathbb Z} d_j F_A(n,j e_1)
                      =O_A(e^{-an}).                                   \tag{4}
$$
Here $e_1$ is one fixed spatial unit axis. Suppose for every word of a countable total family the decay improves to
$$
          \liminf_{n\to\infty}e^{bn}|V_A(n)|<\infty .                     \tag{5}
$$
Then the **unselected** open energy interval $(0,\sqrt{b^2-a^2})$ is empty, so the same holds for the selected physical phase under [the chamber inclusion](WILSON_CONTINUUM_BRIDGE.md#7-open-spectral-gaps-survive-selection-even-with-several-ground-states). Conversely that unselected exclusion implies (5). The gain $b-a$ over the available exponent is the new unproved input. Both (4) and (5) work with $|j|\le K n^2$ for sufficiently large fixed $K$, using the ordered Wilson limits separately for each fixed integer $n\ge1$.

**Construction.** Take a smooth even $2\pi$-periodic function $W$ given on $[0,\pi]$ by a strictly positive bump on $(a,b)$, zero elsewhere, plus a signed correction supported in $(c,\pi)$. Make the correction a smooth nonnegative bump strictly positive on a smaller interval times a real linear combination of $\cos(jt)$ for $0\le j<J_0$. Choose the combination so the Fourier coefficients $d_j$ of $W$ vanish for those indices. The weighted Gram matrix is positive definite by linear independence on every open interval. Use bumps on $(l,r)$ given there by $\exp(-1/(t-l)-1/(r-t))$ with zero extension. Their derivatives of order $s$ are bounded by $C^{s+1}(s!)^2$. Indeed for $e^{-1/x}$ on $x>0$ Cauchy's formula on radius $x/2$ gives $s!(2/x)^s e^{-c'/x}$ and optimizing over $x$ gives the stated bound. Products with the other factor and the finite trigonometric polynomial preserve this estimate by Leibniz's rule. Integrating by parts $s$ times and taking $s$ a small constant times $\sqrt{|j|}$ proves the coefficient estimate. Consequently the tail after $K n^2$ costs $o_A(e^{-bn})$ for large fixed $K$, using $|F_A(n,x)|\le C_A(0)$.

**Proof.** The sum equals $\int e^{-nE}W(k_1)\,d\mu_A$. The periodic copies are harmless. On the support, $|k_1|\ge a$ and on the signed correction $|k_1|\ge c$. The cone gives (4) and an $O_A(e^{-cn})$ bound for the entire correction. Thus (5) forces each tested measure to vanish on
$$
                   \{ E<b,\quad a<|k_1|<b\}.                             \tag{6}
$$
Indeed any positive contribution there admits a restriction of positive mass to $E\le b-\epsilon$, $W(k_1)\ge\epsilon$ for some $\epsilon>0$. This contradicts (5) at every sufficiently large $n$. Conversely an invariant mass of at least $\sqrt{b^2-a^2}$ on the positive spectrum gives (5) directly.

For detail on the invariant mass step, use the [phase average and covariance](WILSON_SHIFT_CELLS.md#5-why-almost-every-cell-carries-a-signal). A countable total family detecting no (6) implies the joint projection there is zero in the ordinary chamber. Take a countable family total in every phase as in that reference and average each nonnegative projection reading. Almost every actor therefore has zero projection there. Any nonzero forward spectral support point of invariant mass $M<\sqrt{b^2-a^2}$ could be Lorentz transformed to momentum $(p,0,0)$ with $a<p<\sqrt{b^2-M^2}$ and energy below $b$, including for $M=0$. This contradicts covariance since (6) is open. Averaging back proves the unselected exclusion. Conversely unselected exclusion implies the same exclusion in almost every phase by the same countable argument. Covariance moves each timelike support point to rest and each nonzero lightlike point to arbitrarily small positive energy, giving the required invariant mass bound. No full-support assumption on phase weights enters this equivalence.

Since $J_0$ is arbitrary the comparison can use only spatially displaced pairs, avoiding any prescribed finite neighborhood of the spatial origin. This alternative isolates a strict improvement to the cone rate. It does not give that improvement for Wilson dynamics.

