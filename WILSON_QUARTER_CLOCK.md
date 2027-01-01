# A four-cut second-moment test on one physical size

27 December 2026 (New York) · Proof for review · [Likelihood estimate](WILSON_QUARTER_RENYI.md) · [Pressure extraction and binary comparison](WILSON_ENTROPY_SEED.md#2-limits-clocks-and-a-binary-comparison) · [Checks](WILSON_QUARTER_ENTROPY_CHECKS.md)

## 1. Sufficient bound

Start at side $n$ ticks divisible by 12. Use the full ordinary isotropic Wilson model at a common bare parameter on all shapes, spectral powers of its normalized transfers, and the four records at intervals $n/4$ on the actual $n^4$ cube. Let $W$ be their joint probability and $U$ the product of the true first-pair and second-pair probabilities. Consider the following **unproved Wilson input**:
$$
           \boxed{\displaystyle
             \int (dW/dU-1)^2\,dU\le .023 .}                       \tag{1}
$$
Under (1), for sufficiently large $n$ uniformly in the bare coefficient, on every spatial cube of side $L\ge n$ the proposed consequence is
$$
         z_L(k)-1\le \exp[-k/(50n)]
                     \qquad (k\in\mathbb N,\ k\ge 2L/3).           \tag{2}
$$
In particular the gap is at least $1/(50n)$ per tick. The criterion does not require an a priori pressure bound or information on a second geometry. There is still a need to transfer this ordinary lattice conclusion to the selected theory, as discussed below. The proof also works if the measure $U$ is the product of two copies of a common symmetric strictly positive continuous density on pairs in the one-cut reference.

## 2. Starting the pressure comparison at order $3/2$

Set $r=3/2$ and $Y_L(k)=\log z_L(k)$. By the first row of [the earlier-time bound](WILSON_QUARTER_RENYI.md),
$$
       rY_n(n/r)-Y_n(n)\le\tfrac12\log(1.023)
       < G(7.2),\qquad
       G(x)=r\log(1+e^{-x/r})-\log(1+e^{-x}).
$$
We give a propagation proof at this value of $r$. The factor $r$ is a time ratio here, separate from the number of observation times in the likelihood inequality.

Consider a sequence $n\to\infty$ obeying (1) and use $n$ ticks as unit. Subtract a per-site constant to set the pressure at the unit cube to zero. Use the pressure extraction of [A42–43](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/barrier.md#2-a-limit-of-large-boxes-for-a-proof-by-contradiction) as in [the entropy comparison §2](WILSON_ENTROPY_SEED.md#2-limits-clocks-and-a-binary-comparison). The hypotheses for that extraction hold with the probe $(1/r,1,1,1)$ and reference $(1,1,1,1)$. Indeed the probe pressure is the bounded moment cost just displayed. Monotonicity gives the common upper bound on larger shapes. Convexity of the log partition in each length gives the lower bounds by secants, extending one side from 1 using the probe at $1/r$. It gives continuity from above at the reference. In the open region with three lengths $>1$ and the fourth $>1/r$, ordered spectra and time derivatives converge along the extraction at all interior shapes by the earlier-clock tail argument there. Write $p$ for the limiting pressure per rescaled four-volume. For $s>1$ set
$$
        R(s)=s^4[p(s/r,s,s,s)-p(s,s,s,s)]\ge0 .
$$
Its upper limit at 1 is at most $\tfrac12\log(1.023)$, by monotonicity at the probe and continuity at the cube.

For the spectrum on spatial side $s$, this $R$ is minus the logarithm of the order-$r$ power sum at time $s/r$. Write $H_t,H_x$ for the thermal entropies with the short and a long side used as time on the probe of size $s$, and $H_0$ for the cube entropy. With a dot denoting a derivative in $\log s$, the pressure derivatives give
$$
               \dot R=4R-r H_t-3r H_x+4H_0 .
$$
When $0<R<(r-1)\log 2$ put $R=G(x)$ with $x>0$. Use the [binary comparisons A41](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/barrier.md#1-one-dimensional-facts), or the tangent proof in §2 of the entropy comparison. The entropy before the power is at least the binary entropy with odds $e^{-x/r}$, and afterwards is at most the one with odds $e^{-x}$. The excited sums at the two clocks are at most those respective odds. Dropping $H_x\ge0$ gives
$$
 \dot R\le 3r\log(1+e^{-x/r})-xv(x/r)+4xv(x),\qquad
                   v(y)=1/(1+e^y).
$$
For $x\ge 7.2$ the right side is at most
$$
        e^{-x/r}\left[-x+3r+x e^{-x/r}+4x e^{-x/3}\right]
                          \le e^{-x/r}(-x+7.175)<0 .               \tag{3}
$$
Both positive terms involving $x$ decrease over this range, and the sum with $3r$ at the left endpoint is less than $7.172$. Thus $R$ cannot escape upward through $G(7.2)$ or leave zero upward. Since $0<-G'(x)=v(x/r)-v(x)\le e^{-x/r}$, (3) gives $\dot x\ge x-7.175$. Starting from above at 1 and integrating,
$$
                  x(s)\ge7.175+.025s\quad(s>1).                    \tag{4}
$$
At $R=0$ use $x=+\infty$. In particular the limiting excited sum at time $s/r$ is bounded by $\exp[-(7.175+.025s)/r]$.

## 3. Uniform return to the lattices

It suffices to handle $k=\lceil L/r\rceil$ since larger powers of excited weights cost at most the same power of their sum. For any sequence $L/n\to s\in(1,\infty)$ finite, (4) gives (2) eventually with strict slack. If $L/n\to1$, use the exact moment at order $L/k$, clock $k$. Its negative log is $(L/n)^4$ times the pressure difference between $(k,L,L,L)$ and the $L$ cube in the rescaled units. The first pressure is bounded by the original probe and the second tends to zero. Thus the same binary comparison at orders tending to $r$ bounds the limiting upper excited sum at $k$ by $e^{-7.2/r}$. This also suffices for (2).

If $L/n\to\infty$, take $m=4000n$. Equation (4) at $s=6000$ gives $z_{rm}(m)-1<e^{-99}$ eventually. Enlarge each of the three spatial lengths successively from $rm$ to $2m$. For one such change the log traces at time $m$ obey
$$
   (r-1)Y_{\rm new}(m)
       \le rY_{\rm new}(m)-Y_{\rm new}(rm)
       \le 2Y_{\rm old}(m)-Y_{\rm old}(2m)\le2Y_{\rm old}(m).
$$
This uses pressure monotonicity for the first length-$m$ numerator and the symmetry of the box with both changed lengths in the subtracted terms. The leading slopes cancel. Hence $u_0=z_{2m}(m)-1<e^{-94}$ by $e^{64e^{-99}}-1<e^{-94}$.

For $t_j=2^j m$ set $u_j=z_{2t_j}(t_j)-1$. At fixed time $t_j$, going from spatial side $2t_j$ to any $L$ between $2t_j$ and $4t_j$ costs a factor at most $4^3$ in the log trace. Indeed in the previous display replace $r$ by 2 on the left and the order on the right by $L/t_j\le4$. For $u_j\le10^{-3}$ the cost in the excited sum is at most 70, since $(1+u_j)^{64}-1\le70u_j$. Squaring the time weights on the largest such cube gives
$$
        4900u_{j+1}\le(4900u_j)^2,\qquad
        4900u_j\le e^{-85\cdot2^j}.
$$
The initial inequality follows from $4900e^{-94}<e^{-85}$. For $2t_j\le L<4t_j$ and $k\ge2L/3$,
$$
          z_L(k)-1\le(70u_j)^{k/t_j}\le e^{-85k/m}\le e^{-k/(50n)} .
$$
This contradicts every violating sequence, giving the asserted uniform implication without any spectrum extraction at growing rescaled sizes.

## 4. Reading (1) and scope

For the actual product reference write $\eta$ for the law of one pair and $C$ for conditional expectation of a centered square-integrable function of the opposite pair given the first. Then
$$
           \|C\|_{\rm HS}^2=\int(dW/dU-1)^2\,dU .
$$
Indeed the centered conditional kernel is $dW/dU-1$. It annihilates constants in both slots. The integral is also the supremum of the sums of squared covariances over two finite orthonormal lists of centered pair functions. This follows by Parseval, using increasing finite parts of complete bases. Reversing the second pair has no effect on the norm. This is a test of **all** these singular values at one cube, stronger than a bound on their largest one.

On the physical route assume the [common-coefficient field and reconstruction hypotheses](WILSON_LOCAL_TO_SELECTED.md) as in [the one-cube proof §5](WILSON_ONE_CUBE_SEED.md#5-scope-of-a-physical-conclusion). Take $n/D\to P$ with $P$ fixed. If (1) holds for all sufficiently fine meshes at all sufficiently large reference volumes using the corresponding bare parameters, (2) yields a selected gap at least $1/(50P)$. Indeed for a fixed physical reading in a slab of $w$ ticks, $L-2w\ge 2L/3$ at sufficiently large reference size. Use [the signed spectral mass estimate](WILSON_ENTROPY_SEED.md#signed-spectral-mass) at that time, taking strict interior bands before passing to the edge. No hypothesis on $(1)$ has been deduced from the measured values of finitely many observables. Nor is a matching of independently tuned auxiliary cubes implicit here.
