# A complex neighborhood for an isolated leading transfer level

23 December 2026 AST · Research proof for review · [Companion determinant and angular bound](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/transfer/swap_branch.md) · [Real-period table](WILSON_SYM27_TERMINAL_TEST.md#3-a-compact-family-of-limiting-pressure-functions)

## 1. Setting

Take a symmetric real-length pressure table as in (3) of the linked argument. Fix two spectator periods. With their common planar bulk removed write $Z(T,s)$ for the partition with clock $T$ and another period $s$. Thus for $T,s>R$
$$
 Z(T,s)=Z(s,T)=\sum_j e^{T\eta_j(s)},\qquad
             H(s)=\eta_0(s)\ge\eta_1(s)\ge\cdots.
$$
The $\eta_j$ have integer multiplicities, with repetitions written out. The removed term in the log is linear in $Ts$. Use $H\ge0$, convex and nonincreasing, and the analytic comparisons (GBR1188–92) of the companion argument. These use the spectral representations separately in the two clocks and local boundedness on real compact subsets. No complex coupling or independent extension of the whole table in several variables is needed.

**Local claim.** Suppose $x>4R$, $H(x/2)\le M$ with $M>0$, and $\eta_0(s)-\eta_1(s)\ge g>0$ throughout $[3x/4,5x/4]$, with infinite gap for a one-term list. Then $H$ extends holomorphically to
$$
        |z-x|< c x\,q,\qquad q=\min(1,g/M),\qquad
                 |H(z)|\le C M .                                    \tag{1}
$$
The constants $c>0,C<\infty$ are numerical, independent of the trace, the rank and spacings among the other levels. The continuation agrees with the real leading exponent on the real part of that disc. The estimate is useful even when the logarithm of the heat trace is much larger than one.

## 2. Bounding the imaginary parts of the roots

Take $\tau=1/M$ in the companion regularized determinant, with the integer truncation order chosen so that its expansion only uses clocks $>R$. At complex $z$ let $\lambda=1/w$ run over the reciprocal zeros of $D_{\tau,N}(w,z)$, adding zero as a possible accumulation point. At real $s$ these are $e^{\eta_j(s)/M}$ and zero. On $\Re z>x/2$ the modulus is at most $e$ by (GBR1191). Moreover
$$
             |\Im\lambda|\le 4 e\,|\arg(z-x/2)| .                   \tag{2}
$$
For example apply (GBR1192) with $a=x/2$, $A=H(a)+M$ and $\mu=e^{-\tau A}\lambda$. In fact the same bound applies with $A$ decreased to $H(a)$ by taking the limit from above, interpreting the angle inequality via
$$
          2|\Im\mu|\le(1-|\mu|^2)\tan|\arg(z-a)|.
$$
If the angle is at most $\pi/4$ use $\tan\theta\le2\theta$ and $e^{\tau H(a)}\le e$. For larger angles the modulus bound suffices. In particular on $|z-x|<r\le x/8$ all these roots have imaginary parts bounded by $C_1 r/x$ with a numerical $C_1$.

## 3. Keeping the top root separate

Let $L=e^{H(x)/M}$, $b_0=q/16$, and $m=L-3b_0$. On the real diameter of a disc of radius $r=c_1 q x$, with $c_1$ sufficiently small numerically, the leading root is within $b_0$ of $L$. Indeed the convexity and monotonicity of $H$ bound its slopes there by $4M/x$ in absolute value. The real separation of the top two roots is at least $1-e^{-g/M}\ge q/2$, so every other root lies below $L-5b_0$. On that diameter all the roots therefore have distance at least $2b_0$ from $m$. Also $m\ge13/16$ and $\lambda=0$ satisfies the same exclusion. By decreasing $c_1$ in (2) we may assume $|\Im\lambda|\le b_0$ throughout the disc.

Consider
$$
          V(z)=\max_{\lambda}\{-\Re[(\lambda-m)^2]\}.
$$
This is subharmonic. For detail, at a fixed base point choose large circles in the $w$ variable avoiding all determinant zeros on the circle. In a neighborhood of the base point, the interior zeros are a finite continuous multiset, holomorphic locally off isolated branch points after removal of repeated factors. The finite maximum including the constant $-m^2$ is subharmonic, by bounded removability and continuity at the exceptional points. Exterior zeros contribute at most $-m^2+O(1/|w|)$, uniformly. This gives continuity at the base point. Wherever the maximum is strictly larger than $-m^2$, it locally comes from a finite multiset by the same bound. At equality the constant lower bound gives the sub-mean inequality. This is the maximum argument of §2 of the companion proof with a different harmonic test.

On the diameter $V\le-4 b_0^2$, and on the whole disc $V\le b_0^2$ by the imaginary-part bound. On either half-disc the harmonic measure of the curved part tends uniformly to zero near the middle of the diameter, in coordinates scaled by $r$. Therefore on a concentric disc of a fixed numerical fraction of $r$ we have $V\le-b_0^2$. In particular no root crosses $\Re\lambda=m$ there. The region $\Re(1/w)>m$ is a bounded disc in the $w$ plane tangent to zero, and $D(0,z)=1$. The number of enclosed zeros stays equal to one, with multiplicity, by the argument principle. The single reciprocal root is holomorphic, has $\Re\lambda>m$ and $|\lambda|\le e$. Its principal logarithm times $M$ gives (1). This proof explains the **linear** dependence of the disc radius on $g/M$. Using just a bound on $|\lambda|$ in the maximum argument would lose powers of the gap.

## 4. Propagating a small real value on a long interval

Here is a quantitative version for subsequent use. Suppose
$$
          H(s)\le D/s\quad(s\ge L/8),\qquad
          \eta_0(s)-\eta_1(s)\ge g\quad(L/4\le s\le4B L)
$$
where $D>0$, $L>16R$, $B\ge2$, and
$$
              H(s)\le \epsilon\quad(BL\le s\le2BL).
$$
Then for $L/2\le s\le2L$,
$$
 \begin{split}
       H(s)&\le M_*(\epsilon/M_*)^\theta,\qquad
       M_*=C'(1+D/L),\\
       \theta&\ge c'\exp[-C'(1+\log B+D/(gL))] .                   \tag{3}
 \end{split}
$$
One may assume $0<\epsilon<M_*$. The same inequalities without a fractional power are understood by continuity at $\epsilon=0$.

Indeed (1) at a center $x\in[L/2,3BL/2]$ with $M=2D/x$ gives discs of radii
$$
            r(x)=c x\min(1,gx/(2D))
$$
and common bound $M_*$ after increasing $C'$. Take $c<1/16$. Adjacent extensions agree by uniqueness on the overlapping real intervals. Begin at $3BL/2$, where the diameter has bound $\epsilon$. Apply the half-disc argument to $\log|H|$ to obtain bound $M_*(\epsilon/M_*)^{c_2}$ on the concentric quarter-disc, $c_2>0$ numerical. Move left in steps of $r(x)/16$, shortening the final step if necessary. At each step the new quarter-disc lies in the old half-disc, since $r$ is nondecreasing. The three-circles inequality bounds that half-disc from the old quarter-disc and full disc with exponent $1/2$. For the outer radius use the limit from below. The number of steps is at most
$$
       1+16\int_{L/2}^{3BL/2}\frac{dx}{r(x)}
                    \le C_3(1+\log B+D/(gL)).
$$
Each full step contributes at least $1/16$ to the integral. This proves (3). The small input here is at a range of large lengths. There is no asserted estimate at smaller lengths without quantitative separation of the first level along the intervening interval.

