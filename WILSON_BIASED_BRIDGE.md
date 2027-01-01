# A finite time bridge with update rates chosen for a target mass

27 December 2026 (New York) · Conditional implication for review · [Tilted estimate](WILSON_TILTED_DISSIPATION.md) · [Sharpness and equal rates](WILSON_BRIDGE_THRESHOLDS.md) · [Checks](WILSON_BRIDGE_WEIGHT_CHECKS.md)

## 1. A test on a single fixed interval

Assume the analytic and reconstruction hypotheses of [the one-angle passage](WILSON_ONE_ANGLE.md) on the original periodic Wilson four-cubes. Use $n+2$ full spatial cuts $X_0,\ldots,X_{n+1}$ spaced by an integer physical length $\ell\ge1$ with **one fixed** $n\ge2$. For interior sites let $P_i$ be the conditional expectation omitting cut $i$ and $D_i=1-P_i$. It resamples from the ordinary Wilson bridge between the two neighbors. Nothing is changed in that bridge law.

Fix a desired rate $\theta>0$ in cut steps. Write
$$
 p=\frac{e^\theta}{2\cosh\theta},\qquad q=1-p,\qquad
 w_i=\frac{1}{p-q}\left(i-(n+1)\frac{e^{2i\theta}-1}
                                         {e^{2(n+1)\theta}-1}\right).
$$
These are expected absorption times for a walk that jumps left with probability $p$ on the interval. Indeed $w_0=w_{n+1}=0$ and
$$
             w_i-pw_{i-1}-qw_{i+1}=1.                             \tag{1}
$$
They are strictly concave and positive in the interior. At zero tilt they would be $i(n+1-i)$. Put $K=\sum_{i=1}^n w_i D_i$.

Here is a sufficient **open Wilson estimate** on all real $|A(X_0,\ldots,X_{n+1})|\le1$, optionally separately gauge invariant on each cut:
$$
  \boxed{\displaystyle
              \|KA\|_2^2\ \ge\ \sum_{i=1}^n w_i\|D_i A\|_2^2-\epsilon,
                  \qquad \overline{\lim}\,\epsilon=0.}              \tag{2}
$$
Use the ordered mesh and then volume limits with the same $\epsilon\ge0$ for all tests. There is no required rate of convergence. The end cuts can enter $A$. The conclusion is
$$
           \boxed{\displaystyle m_{\rm selected}\ge\theta/\ell.} \tag{3}
$$
The coefficient in (2) is **one**, also at a strictly positive target mass. The weights themselves carry the mass information. The mean-zero gap of $K$ for every pair of end values would be a stronger demand. The difference matters when some bounded readings become almost unchanged by the local updates. A two-round probability version follows by choosing one site with probability $w_i/\sum_j w_j$ independently each round. With $S=\sum w_j$, $T=1-K/S$ and $p_j(A)$ the expected squared difference between readings at rounds $0,j$ as in [the previous test](WILSON_TWO_RESAMPLINGS.md), (2) says
$$
                       p_2(A)\le(2-1/S)p_1(A)+2\epsilon/S^2.
$$
The time reflection of (2) holds with the same error.

The argument uses sums of translated short interval estimates as in [Knabe-type finite-size criteria](https://arxiv.org/abs/1512.00088). Here we weight the translates in the propagation direction, choose the local rates using (1), and apply the result to a bounded heat evolution in the true law. This gives the target exponent without a separate estimate turning a global update gap into a correlation length. [The binary chains](WILSON_BRIDGE_THRESHOLDS.md#1-matching-the-exponent) attain that exponent.

## 2. From an exponentially weighted derivative to the physical mass

Choose any $0<s<\theta$, and put
$$
               \lambda_s=\sinh(s)\sinh(\theta-s)/\cosh\theta>0 .
$$
Take the two readings $f,g$ in [the one-angle proof](WILSON_ONE_ANGLE.md#2-making-the-remainder-insensitive-to-every-small-physical-cube), projecting $\Theta F$ and $G=\tau_{k\ell}(F-\tau_{2\ell}F)$ onto a long grid. Here $k\ge1$ is fixed. Choose $F$ bounded by one in the small open box there. Their respective bounds are one and two and their site supports are contained in $\{-1,0\}$ and $\{k,k+1,k+2,k+3\}$. In particular $\mathbb E[(\Theta F)G]=\langle f,g\rangle$. On sites $-M,\ldots,M$ run equal-rate heat
$$
      L_M=\sum_{i=-M}^M D_i,\qquad S_t=\exp(-tL_M).
$$
Keep several extra grid sites unused at either end, as in [the tilted estimate](WILSON_TILTED_DISSIPATION.md). For $M\to\infty$ sufficiently slowly, that estimate gives for $0\le t\le 2T$, $T=\sqrt M$,
$$
 \begin{aligned}
   \sum_{|i|\le M}e^{2si}\|D_i S_t f\|^2
                  &\le 2 e^{-2\lambda_s t}+o(1),\\
   \sum_{|i|\le M}e^{-2s(i-k)}\|D_i S_t g\|^2
                  &\le 16 e^{-2\lambda_s t}+o(1).
 \end{aligned}                                                     \tag{4}
$$
The errors times $T$ still tend to zero. Indeed $D_i$ has Hilbert norm at most one, giving the indicated initial bounds, and the second line uses the reflected estimate. The two sets of weights give a constant product after taking square roots. Thus
$$
 \begin{aligned}
 |\langle f-S_{2T} f,g\rangle|
   &=\left|2\int_0^T\sum_{|i|\le M}
                 \langle D_i S_t f,D_i S_t g\rangle\,dt\right|\\
   &\le e^{-sk}\big( \sqrt{32}/\lambda_s+o(1)\big).
 \end{aligned}                                                     \tag{5}
$$

For $H=S_{2T}f$ use (4) also to the left for $f$ with a fixed initial constant. This makes the unweighted sum of squared gradients at all active sites vanish. At the two inactive neighbors the endpoint error tends to zero by [the support calculation](WILSON_TILTED_DISSIPATION.md#3-finite-ends-and-the-order-of-limits), and other sites are unused. Then $|H|\le1$ is predictable up to $o(1)$ after omitting any one cut. Every cube of radius $\ell/20$ meets at most one cut. The [fixed physical box result](WILSON_SMALL_BOX_TAIL.md) applies with that radius and $F$ in a box of radius less than $\ell/80$. It gives $\langle H,g\rangle=\mathbb E[HG]\to0$ in ordered upper absolute limit. We get
$$
       \overline{\lim}\,|C_F(k\ell)-C_F((k+2)\ell)|
                          \le\sqrt{32}\,e^{-sk}/\lambda_s .
$$
By [the reflected measure argument](WILSON_ONE_ANGLE.md#3-passing-to-the-mass), this excludes positive physical energies less than $s/\ell$ on the selected fields. Now send $s$ up to $\theta$. The divergence of the prefactor at the endpoints causes no loss of exponent. Nothing in this calculation proves (2) in the Wilson law.
