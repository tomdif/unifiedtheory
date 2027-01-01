# A finite-time gap inequality from an average over two partition functions

24 December 2026 AST · Proof for review · [Infinite-time relation](WILSON_FISHER_SPECTRUM.md) · [Disk obstruction](WILSON_FISHER_DISK.md) · [Earlier thermal transport](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/crossover/fisher.md)

## 1. A real inequality with no thermal error

Use the [spectral note's](WILSON_FISHER_SPECTRUM.md) conventions with spatial sides at least five. Choose any positive integer $n$ and any bounded smooth Green domain $\Omega$ containing $0,B$, $B>0$. The strip version below follows by exhaustion. Write
$$
         A=Z_n^2,\qquad C=Z_{2n},\qquad D=A-C,\qquad W=C/D .
$$
Remove common factors in meromorphic ratios. For real $B$, let $s=e^{-n\gamma(B)}$. Normalize the sequence of $n$th powers of transfer eigenvalues to start with $1,s$. Then
$$
        0<W(B)=\frac{\sum_i a_i^2}{(\sum_i a_i)^2-\sum_i a_i^2}
                         \le\frac{1+s^2}{2s}=\cosh(n\gamma(B)).
                                                                    \tag{1}
$$
Indeed appending a smaller nonnegative term cannot increase the purity $\sum_i a_i^2/(\sum_i a_i)^2$. If the old terms sum to $S$ with sum of squares $Q$, the new term $v$ satisfies $v S\le Q$. Thus $(Q+v^2) S^2\le Q(S+v)^2$. Pass to the limit.

Use the Green function of the segment $[-1,1]$ with pole at infinity,
$$
    g(w)=\log|w+\sqrt{w^2-1}|,
$$
with branch asymptotic to $w$ for the square root, and value zero on the segment. At the real point (1) gives
$$
                        g(W(B))\le n\gamma(B).                    \tag{2}
$$
This is sharp for a two-level system. Large numbers of low levels can make the left side zero, so a useful lower bound may require taking a larger $n$.

## 2. Zeros to count

For $t\in[-1,1]$ let
$$
       F_t=C-tD=(1+t)Z_{2n}-t Z_n^2,\qquad
       \eta(dt)=\frac{dt}{\pi\sqrt{1-t^2}}.
$$
Count zeros with multiplicity. Write $[f]$ for the zero measure of an entire function and let $J$ be the common divisor of $A$ and $C$, taking the smaller multiplicity at each point. The positive measure
$$
                   \beta_n=\int [F_t]\,d\eta(t)-J
$$
has no contribution at a common zero just from its common multiplicity. The following inequality at an arbitrary finite clock has no logarithm of the volume or clock length:
$$
 \boxed{\displaystyle
     \gamma(B)\ \ge\ 4G_\Omega(B,0)
             -\frac1n\int_{\Omega}G_\Omega(B,z)\,d\beta_n(z).}     \tag{3}
$$
More sharply one can subtract the other zeros of $D$ after cancellation from the cost inside (3), as in (5) below. One can always upper bound the cost in (3) by keeping all the raw zeros of $F_t$.

For the proof the elementary arcsine identity is
$$
        g(w)=\log 2+\int\log|w-t|\,d\eta(t).
$$
Substitute $w=(a+a^{-1})/2$, $|a|\ge1$, $t=\cos\theta$ and average the logarithm of the two factors $a-e^{\pm i\theta}$ over the circle. The logarithmic singularities on the unit circle are integrable. In particular
$$
       g(W)=\log 2+\int\log|F_t|\,d\eta(t)-\log|D|.                \tag{4}
$$
This holds in local $L^1$ even at common zeros. For example, the averaged middle term is subharmonic with locally integrable negative part by Jensen since $F_t(0)=1$ and the functions are uniformly bounded above in modulus on compact sets. Alternatively factor the local common divisor before averaging. The formula gives the distributional Laplacian and the only possible positive logarithmic poles of $g(W)$ are the poles of the reduced $W$.

Green's formula yields the exact identity
$$
 \begin{aligned}
 g(W(B))={}&\int_{\partial\Omega}g(W)\,d\omega_B
             +\int_\Omega G_\Omega(B,z)\,d([D]-J)(z)\\
           &-\int_\Omega G_\Omega(B,z)\,d\beta_n(z).             \tag{5}
 \end{aligned}
$$
Use regular domains first or approach their boundaries from inside. The boundary term is nonnegative. Equation (3) of the spectral note gives $[D](\{0\})=4n$ since $D=2\operatorname{Tr}(\wedge^2 T)^n$ has nonzero leading coefficient there. The only discarded interior terms are nonnegative. This proves (3). At a possible real zero of one member of the family the averaging is important. It is the averaged logarithm, finite at $B$ since $D(B)>0$, that enters the argument.

For a strip or a conformal image of one, pass to an increasing sequence of interior disks in the uniformizing coordinate. Formula (3) survives by monotone convergence of the two displayed contributions separately, with an infinite cost allowed. In particular the test $\int G\,d\beta_n\le(4-\epsilon)n G(B,0)$ for any one $n$ gives a lower bound $\epsilon G(B,0)$, with $G$ as in (1) of the spectral note.

## 3. Using only positive mixtures on the real line

Restrict to $t\in[-1,0]$ with the arcsine law on that interval. The functions $F_t$ are convex combinations of $Z_{2n}$ and $Z_n^2$, positive on the real axis for the ordinary partition. Replace $g(W)$ by $g(2W+1)$ and $\log 2$ by $\log4$ in (4). Since
$$
    \operatorname{arcosh}(1+2\cosh u)
               \le u+\operatorname{arcosh}3\qquad (u\ge0),
$$
(3) then holds with an extra subtraction $\operatorname{arcosh}(3)/n$. This follows immediately by applying $\cosh$ to both sides. Thus positive mixtures suffice at a modest extra cost when $n G(B,0)$ is large. The proof does not require analyticity of a logarithm on a domain free of zeros.

## 4. The limiting cancellation

With the full arcsine law the averaged zero measure before subtracting $J$, divided by $n$, converges locally weakly to $2\mu$. Indeed at almost every complex $z$ the leading eigenvalue has a single value, with some multiplicity $m$. Dividing $F_t$ by its $2n$th power gives a limit $m(1-t(m-1))$. The logarithm of the absolute value of this affine polynomial can be averaged even if it has a root on the interval. More explicitly the function
$$
        (a,b)\mapsto\int\log|a-t b|\,d\eta(t)
$$
is continuous away from $(0,0)$ by the arcsine identity, including at $b=0$ by direct continuity. Thus the normalized averaged logarithm tends to $2u$ almost everywhere. Local upper bounds and its value zero at the origin give $L^1_{\rm loc}$ convergence by subharmonic compactness. In (5) the full signed cost divided by $n$ therefore tends in distributions to $2\mu-\sigma$. The same proof works for the positive mixtures.

Taking a positive part **after** this limiting cancellation, as in the spectral note, can be much cheaper than bounding all the finite-clock zeros individually. At finite $n$, (3) is a sufficient condition. The required upper estimate for the Wilson family in a physical strip remains open.

