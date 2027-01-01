# From a single unpinned diffusion to a pressure gap

26 December 2026 (New York) · Proof for review · [Product comparison](WILSON_UNPINNED_RATIO.md) · [Pressure criterion](WILSON_PROJECTED_PRESSURE_DENSITY.md) · [Transfer to selected fields](WILSON_LOCAL_TO_SELECTED.md)

## 1. Statement

Consider a product of $N$ compact connected Lie groups, each with a bi-invariant metric, normalized Haar measure and diameter at most $d_0$. In the application each is $SU(2)$ with the unit-sphere metric. The coordinates are labeled by times on the circle of length $2n$. Denote the circular distance between the labels of $i,j$ by $d_{ij}$. Take a smooth periodic Hamiltonian $H$, Gibbs law $\mu$, and the **unpinned** generator
$$
             \mathcal L=\Delta-\nabla H\cdot\nabla .
$$
Write $b_i$ for the force $-\nabla_i H$ translated back to the identity by right translation. Assume nonnegative numbers $A_{ij}$ such that
$$
 |b_i(x)-b_i(y)|\le\sum_j A_{ij}\operatorname{dist}(x_j,y_j),\qquad
                 \max_i\sum_j e^{\theta d_{ij}} A_{ij}\le M          \tag{1}
$$
for some $\theta>0$. This is a temporal locality assumption. It uses a summable transverse norm, allowing entire spatial slices in a neighborhood. One may bound the constants by the partial derivative norms of these translated forces, including the frame derivative on the same site.

Assume the opposite collars in the [product comparison](WILSON_UNPINNED_RATIO.md) are separated by more than $2R$ on the circle. Let $D_0$ be the relative entropy to $\mu$ of an input distribution independent between time slices. Product Haar works, with $D_0\le\operatorname{osc} H$. Let $\epsilon_2,\epsilon_4$ be the compatible action errors of §3 there, zero for exact gluing. If for this one periodic measure
$$
       \operatorname{Ent}_\mu(f^2)\le\frac2\lambda
                               \int|\nabla f|^2\,d\mu,\qquad\lambda>0 ,
$$
then
$$
 \boxed{\displaystyle
 B(2n)=\log\frac{Z(2n)^2}{Z(4n)}
    \le (4D_0+2Nd_0^2 M)
           \exp\left(-\frac{2\lambda\theta R}{M+\lambda}\right)
                          +2\epsilon_2+\epsilon_4.}                \tag{2}
$$
There is no log-Sobolev assumption for pinned cylinders, the $4n$ law, an interpolated seam, or a truncated model. There is no requirement of positivity in operator order on this coarse system. Equation (7) below replaces even the periodic log-Sobolev assumption by a test for relaxation from **one initial law**.

## 2. An independent pair of collars from local simulations

Run the full diffusion $X$ from the indicated input, using independent standard Brownian motions at each coordinate with noise amplitude $\sqrt2$ in a right-invariant orthonormal frame. In the Stratonovich convention the sum of squares is the group Laplacian. For each time origin $a$ run a second process $X^{[a]}$ only in the slab of temporal radius $R$ about $a$. Keep exterior coordinates fixed at deterministic values. In the slab use the same initial values and Brownian motions as $X$. Define a new adapted path $Y_i$ by taking coordinate $i$ from the process centered at its own time. Its initial law is unchanged. Any two sets of output times more than $2R$ apart are independent, since the underlying sets of input variables and noises are disjoint. The overlapping simulations elsewhere do not enter that assertion.

For two coordinates driven by the same Brownian motion and the same instantaneous translated drift the common motion acts by left multiplication and preserves their distance. More formally, differentiate $x^{-1}y$ by the Stratonovich product rule. All noise terms cancel, and the remaining speed is the norm of the difference of the translated drifts by bi-invariance. Length of this relative path bounds distance even at the cut locus. For $i$ in the slab it follows that
$$
 \operatorname{dist}(X_i(s),X_i^{[a]}(s))\le
      \int_0^s \sum_j A_{ij}\operatorname{dist}(X_j(v),X_j^{[a]}(v))\,dv .
$$
Weight by $\exp[-\theta d(i,a)]$ with $d(i,a)$ circular time distance from $i$ to $a$. Outside the slab use $d_0 e^{-\theta R}$. The triangle inequality and (1) give by Gronwall
$$
        \max_i e^{-\theta d(i,a)}
              \operatorname{dist}(X_i(s),X_i^{[a]}(s))
                      \le d_0 e^{Ms-\theta R}.                     \tag{3}
$$
In particular $Y$ has the original independent driving noises with an extra adapted drift $u$. Indeed for $i$ at time $a$ its actual drift is $b_i(X^{[a]})$ instead of $b_i(Y)$. Compare each to $b_i(X)$ and use (3) and (1). This yields
$$
             |u_i(s)|\le 2d_0 M e^{Ms-\theta R},\qquad
       \int_0^t \mathbb E |u(s)|^2 ds
               \le 2Nd_0^2 M e^{2Mt-2\theta R}.                   \tag{4}
$$
All the drift comparisons are pathwise. The error is measured in a squared norm summed over sites.

## 3. Entropy of a process with extra adapted drift

Let $P_t$ be the unperturbed semigroup, $\nu_t$ the law of $Y_t$, and $\mu_0$ its starting law. For any smooth $g$ and $p>1$, apply Itô to $\log P_{t-s}e^{g/p}(Y_s)$. The drift contribution has the form $-|v|^2+u\cdot v\le |u|^2/4$, where $v$ is the gradient of the log. Compactness makes the martingale integrable. Thus
$$
     \nu_t(g)\le p\mu_0(\log P_t e^{g/p})
                      +\frac p4\int_0^t\mathbb E|u|^2 ds.           \tag{5}
$$
In particular no regularity of a density of the combined local simulations is presumed.

For $q=1+(p-1)e^{2\lambda t}$ one has $\|P_t f\|_q\le\|f\|_p$ under the stated inequality. To verify it, differentiate $\log\|P_s f\|_{q(s)}$ for positive smooth $f$ and write $v=P_s f$. Multiply the derivative by $q^2\int v^q d\mu$. The result is $q'\operatorname{Ent}_\mu(v^q)-4(q-1)\int|\nabla v^{q/2}|^2d\mu\le0$. Entropy duality applied to the first term in (5) now gives
$$
       D(\nu_t\Vert\mu)
          \le \frac p q D_0 + \frac p4\int_0^t\mathbb E|u|^2 ds.    \tag{6}
$$
Indeed $\mu_0(\log F)\le[D_0+\log\mu(F^q)]/q$ and $\mu[(P_t e^{g/p})^q]\le\mu(e^g)^{q/p}$. Supremizing over smooth tests yields the relative entropy by compact approximation. This variational formula follows by tilting by $e^g$ for the inequality and approximating bounded truncations of the log density for equality. A singular part gives an infinite supremum.

Take $p=2$ and $t=\theta R/(M+\lambda)$. The first coefficient in (6) is at most $2e^{-2\lambda t}$. Using (4) in the second term and then the product bound (4) of the preceding note proves (2). The case $M=0$ is included.

## 4. One initial law, without a log-Sobolev bound

Let $f_0=d\mu_0/d\mu$, $C(t)=\int (P_t f_0)^2\,d\mu$. For $p=2$ in (5), Jensen and Cauchy–Schwarz give
$$
 2\mu_0(\log P_t e^{g/2})
    \le 2\log\int (P_t f_0) e^{g/2}\,d\mu
    \le\log C(t)+\log\mu(e^g).
$$
Only reversibility was used. Therefore
$$
 \boxed{\displaystyle
  B(2n)\le 2\log\langle f_0,P_{2t}f_0\rangle_\mu
          +2Nd_0^2 M e^{2Mt-2\theta R}+2\epsilon_2+\epsilon_4 .}    \tag{7}
$$
This is a single scalar return test on the unpinned law. An overlap with slow modes is allowed, provided its **log cost per spatial volume** vanishes fast enough in the ordered limits. For instance an exactly conserved sector of fixed positive probability can cost $O(1)$ in that log. No estimate on the worst mean-zero function is required. Conversely a global $L^2$ gap applied directly to $C(t)-1$ can lose an exponential factor in the initial volume. One should not infer (7)'s desired small density from a finite-volume gap by that calculation.

## 5. Reducing both costs to the area of the cuts

Only the left and right collar outputs need to be independent. In §2 construct $Y_i$ by the local procedure on those two collars, with $Y_i=X_i$ everywhere else. Call their union $\Sigma$. The drift bound in (4) improves to $2d_0 M e^{Ms-\theta R} e^{-\theta d(i,\Sigma)}$ at each site. For sites outside the collars compare $b_i(X)$ with $b_i(Y)$, differing only in the collar coordinates. Thus one may replace $N$ by
$$
                   N_{\rm eff}=\sum_i e^{-2\theta d(i,\Sigma)} .
$$
With at most $c L^3$ sites per time and two collars of width $h$, this is at most $c L^3[2h+4/(e^{2\theta}-1)]$. This version needs initial independence only between the two $R$-neighborhoods of the collars.

Split the circle into two halves centered on the collars (cut between adjacent slices) with the two neighborhoods in different halves. Take the input to be the law after deleting all interactions meeting both halves. If their sum $W$ has oscillation at most $C L^3$, then $D_0\le C L^3$ and $\log\int f_0^2 d\mu\le C L^3$ by the likelihood ratio $e^W/\mu(e^W)$. One can also use $W$ itself as a scalar initial perturbation in (7), obtaining
$$
        \langle f_0,P_{2t} f_0\rangle_\mu
                  =\frac{\mathbb E_\mu e^{W(X_0)+W(X_{2t})}}
                         {(\mathbb E_\mu e^W)^2} .                  \tag{8}
$$
Here $X$ in (8) is the **stationary** full diffusion. Hence the second test concerns only one equilibrium two-time measurement on the original torus, with no altered forces. For fixed interaction range the prefactor of (2) is now proportional to area at every $n$.

## 6. Units and the missing Wilson estimate

Let a coarse tick have fixed physical length $\ell>0$. Suppose $N=O(n L^3)$, $D_0=O(nL^3)$, and $\lambda,\theta$ are bounded below by positive constants with $M,d_0$ bounded above, all uniformly over the cutoffs and the tested volumes. Use an even physical progression $u=2n\ell$ compatible with the fine measurement, or compatible rounded clocks under the clock comparison hypotheses of the pressure test. For a fixed collar width take $R=n/2-O(1)$ with strict separation. Equation (2) with exact gluing gives upper exponential rate of decay at least
$$
                   \frac{\lambda\theta}{2\ell(M+\lambda)}
$$
for the positive part of the log ratio per spatial volume. With compatible exponentially decaying potentials and truncation at $h=\lfloor\delta n\rfloor$, $0<\delta<1$, take $2R<n-h$ and $2R=n-h-O(1)$. For a tail exponent $\eta$ as in the product comparison replace the rate by
$$
         \frac1{2\ell}\min\left\{\frac{\lambda\theta(1-\delta)}{M+\lambda},
                                                       \eta\delta\right\}.
$$
Equation (7) gives the analogous test with $t=c n$, $2Mc<\theta(1-\delta)$, if the ordered upper limit of $L^{-3}\log C(cn)$ is exponentially small in $n$. The bounds pass to the fine action if the additional log normalization errors per spatial volume vanish in the ordered limits or have a positive exponential rate, using the smaller rate. The physical spatial volume is proportional to $L^3$ at fixed $\ell$.

For the reflection-positive fine law, $0\le B_{\mathcal V}\le2Y\le2B$ by projecting the trace and retaining the vacuum. Thus these are sufficient estimates for [the pressure criterion](WILSON_PROJECTED_PRESSURE_DENSITY.md#1-thresholds) and under [the local-to-selected assumptions](WILSON_LOCAL_TO_SELECTED.md) for the selected gap. They require a genuine **uniform** relaxation or return estimate, plus locality and pressure matching on the actual refining trajectory. A curvature calculation on a single bare strong-coupling lattice does not provide those inputs. In particular the fixed-physical-scale hypothesis on $\ell$ is essential to this formulation.
