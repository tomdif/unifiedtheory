# Periodic heat flow and the gap of the mixed SU(2) transfer operator

24 December 2026 AST · Proof for review · [Hamiltonian calculation](WILSON_SPIN_GRADIENT.md) · [Route D, Wave 36, §4](mass_gap_swarm_20261221/route_d_rg_bridge/WAVE36_PILLAR4_SQUARE_TANGENT_SPLIT_APE2_QUIET_ROUGH_AND_SPIN_GRADIENT.md) · [Interval checks](scripts/wilson_spin_kicks.py) · [Values](data/wilson_spin_kicks.json) · [Lean](UnifiedTheory/Audit/WilsonSpinKicks.lean)

## 1. The operator and two bounds

Use the gauge-invariant Hilbert space on the periodic spatial cube $L^3$, $L\ge6$. As in the [continuous-time estimate](WILSON_SPIN_GRADIENT.md#1-claim-and-normalizations), write $H_0=-\sum_e\Delta_e/2$ for the unit three-sphere Laplacians with this factor, $V=\sum_p\operatorname{Tr}(U_p)/2$, and $M=3L^3$. For $\tau>0$ and $g$ complex let
$$
                     T=e^{-\tau H_0} e^{g V}.
$$
We give two sufficient conditions for an algebraically simple eigenvalue $\lambda_*\ne0$ with all remaining eigenvalues satisfying
$$
               |\lambda|\le|\lambda_*|\exp(-G),\qquad G>0.             \tag{1}
$$
The constants are independent of $L$. The statement also holds with half of the heat time on each side of the multiplication. Indeed the nonzero generalized eigenspaces of $AB$ and $BA$ are isomorphic via the two factors, since the compositions are invertible there. In particular for real $g$ this gives a gap for a positive self-adjoint transfer operator. The bound in units of heat time is $G/\tau$.

The first condition recovers the Hamiltonian estimate as $\tau\downarrow0$ with $g=d\tau$. The second uses a varying exponential weight in spin to make use of the time available for diffusion. For example at $\tau=1$ the latter allows $|g|\le0.1274$ with $G>2.82$. Route D's bound $(1-e^{-6\tau})/16$ at that time is below $0.06235$. These are bounds at fixed spatial spacing. Neither the removal of the spatial cutoff nor the Wilson-time theory is part of this result.

## 2. A correction concerning periodic Green functions

Route D's periodic equation (4.2) is useful with the directed time difference $[t-s]_\tau\in[0,\tau)$. The next estimate needs care. Let
$$
             K_r(t,s)=\frac{r e^{-r[t-s]_\tau}}{1-e^{-r\tau}} .
$$
Each row integrates to one. For two different rates, the map $F_i\mapsto\int K_{r_i}(t,s)F_i(s)\,ds$ need not have norm one in $\sup_t\sum_i |F_i(t)|$. At $t=0$ take the first component to be the indicator that $[-s]_\tau\in[0,c]$, and the second its complement. For $0<c<\tau$, $r_1>r_2$, the output sum there is
$$
            1+\frac{1-e^{-r_1 c}}{1-e^{-r_1\tau}}
             -\frac{1-e^{-r_2 c}}{1-e^{-r_2\tau}}>1 .
$$
This follows by the strictly decreasing likelihood ratio as a function of elapsed time. Continuous cutoffs give the same strict inequality. In particular one cannot use just normalization to pass to the supremum of the sum in that derivation. There is also no reason to evaluate the entire quadratic source at the highest possible frequency.

Here is a repair that keeps the angular estimates. For each labeling $\mathbf n$, take the projective tensor product of the vertex Hilbert spaces in [the spin-network norm](WILSON_SPIN_GRADIENT.md#2-a-norm-on-spin-networks) **and one scalar factor $C([0,\tau])$ with the supremum norm**. Thus a summand has **fixed** vertex tensors, times a continuous scalar function of time. Denote the sum over labels of the resulting costs by $\widehat A$. This controls the sum of the time suprema of the block norms. It also controls changes of direction within each block. Use the weights
$$
 C_n=n(n+2),\quad w_n=2C_n/(n+1),\quad
 C(\mathbf n)=\sum_e C_{n_e},\quad W(\mathbf n)=\sum_e w_{n_e}
$$
and let $\widehat W$ denote the weighted norm on the zero Haar mean representative, with $\widehat S=\widehat W/M$. Write $Q$ for deletion of the constant. In operator expressions a hat on a norm refers to the time factor, with no periodic endpoint identification unless specified.

For fixed input tensors, the earlier Cauchy–Schwarz and marginal calculations apply unaltered. Multiply the two scalar time factors and bound their product by the product of their norms **before** taking the infimum. For $\Gamma=\sum_e\nabla_e f\cdot\nabla_e h$ and $u$ invariant under the spatial translations and cubic rotations, this gives
$$
 \|\Gamma(u,k)\|_{\widehat A}\le\widehat S(u)\|k\|_{\widehat W}/6.
$$
The same estimates apply to the corresponding norms at a single time. In particular all scalar products here are bilinear. No conjugation enters the heat equation. The circular inverse $\mathcal B(u,k)=(\partial_t+H_0)_{\rm per}^{-1}Q\Gamma(u,k)/2$ has multiplier $K_{C/2}/C$ on each nonconstant block, acting by integration on its scalar factor. Thus
$$
      \|\mathcal B(u,k)\|_{\widehat W}\le\widehat S(u)\|k\|_{\widehat W}/6 .          \tag{2}
$$
This proves the bound corresponding to (4.3) by contraction when $24|g|/(1-e^{-6\tau})<3/2$. We improve it next.

## 3. Keeping the actual frequencies of pairs of squares

For $|g|\le g_0$ set
$$
 F=\frac{24g_0}{1-e^{-6\tau}},\qquad
 t_r=\frac{\log\left(\frac r{12}\frac{1-e^{-12\tau}}{1-e^{-r\tau}}\right)}{r-12},
 \qquad p_r=e^{-12t_r}\quad(r=9,13,16).
$$
Indeed the $K_r$ average of $e^{-12s}$ equals
$$
 \frac{r}{r-12}\left(e^{-12t}-\frac{1-e^{-12\tau}}{1-e^{-r\tau}}e^{-rt}\right).
$$
It solves $v'=r(e^{-12t}-v)$ with equal endpoint values strictly between $e^{-12\tau}$ and $1$. Its unique maximum is at $t_r$ and equals $p_r$.

Put
$$
 a=\tfrac38p_9+\tfrac{35}{104}p_{13}+\tfrac1{16}p_{16},\quad
 b=(a-\tfrac8{104}p_{13})/8,\quad
 D=9-6F+(1-a)F^2+bF^3/3,\quad s=3-\sqrt D .
$$
**First condition.** If $D>0$ and $F+aF^2/6<3$, then (1) holds with
$$
               G=\tau\min\{3\sqrt D,\ 2\sqrt D+2(1-161/208)F\}.       \tag{3}
$$

Write $u_1=g e^{-6t}V/(1-e^{-6\tau})$, $u_2=\mathcal B(u_1,u_1)$. The first, second and third rows of [the shared-square calculation](WILSON_SPIN_GRADIENT.md#4-the-first-two-orders-and-a-three-link-saving) have $C/2=9,13,16$ respectively. The common time factor $e^{-12t}$ thus improves their costs by $p_9,p_{13},p_{16}$. The exclusion of the ineligible link of label 2 from the second row costs exactly $(8/104)p_{13}$ before discounting one of four partners by a half. The fixed-tensor calculation in §2 retains the three-link estimate. Hence
$$
 \widehat S(u_1)\le F,\quad
 \widehat S(u_2)\le a F^2/6=:y,\quad
 \widehat S(\mathcal B(u_1,u_2))\le(a-b)F^3/36 .
$$
Set $t_*=s-F-y\ge0$, using $(3-F-y)^2-D=(a-b)F^3/3+a^2F^4/36$. On the ball $\widehat S(u-u_1-u_2)\le t_*$ of spatially symmetric functions the map
$$
                     u\longmapsto u_1+\mathcal B(u,u)
$$
has image in the same ball by $[2(a-b)F^3/6+2Ft_*+(y+t_*)^2]/6=t_*$. Its Lipschitz constant is at most $s/3<1$. This proves existence with $\widehat S(u-u_1)\le s-F$.

The fixed point has finite $\widehat A$ norm with weight $1+C$ by the Green formula. Consequently it is twice continuously differentiable in space, and coefficientwise differentiation gives the equation with continuous time derivative on the closed interval using one-sided values at the ends. This uses the uniform bounds on the series for $H_0u$ and $\Gamma(u,u)$. We have
$$
    \dot u=-H_0u+Q\Gamma(u,u)/2,\qquad u(0)=u(\tau)+gV.               \tag{4}
$$
Let $c(0)=0$, $\dot c=\int\Gamma(u,u)/2$ with probability Haar. Then $e^{u(t)+c(t)}=e^{-tH_0}e^{u(0)}$ by the product rule and uniqueness of the heat solution. With $f=u(\tau)$ this proves $Te^f=e^{c(\tau)}e^f$. In particular the logarithm used to construct the solution does not require a prior assumption of nonvanishing.


## 4. The rest of the spectrum

For any $k_0$ with smooth data as specified below, form
$$
      k(t)=Q\left[e^{-u(t)-c(t)}e^{-tH_0}(e^{u(0)}k_0)\right].
$$
Then $k(0)=Qk_0$ and
$$
                    \dot k=-H_0 k+Q\Gamma(u,k).                      \tag{5}
$$
If $e^f k_0$ is an eigenvector of $T$ with eigenvalue $\lambda\ne0$, then $k(\tau)=\lambda e^{-c(\tau)} k(0)$. The same statement with multiplier one holds for a candidate first generalized vector of the leading eigenvalue with inhomogeneous term proportional to $e^f$.

At fixed volume these data and $k$ have the coefficient regularity needed here. Every such eigenvector or first generalized vector belongs to the range of $e^{-\tau H_0}$ on $L^2$. Each coefficient norm is bounded by a polynomial in $1+C$ times its $L^2$ norm at this volume, by [the fixed-volume estimate](WILSON_SPIN_GRADIENT.md#6-all-eigenvectors-and-algebraic-simplicity). Thus the heat output has finite $A$ norm with any fixed exponential weight in total spin. The norm $\widehat A$ with weight $1+C$ is a Banach algebra up to a constant since $C_\ell\le2(C_n+C_m)$ on fusion. It contains $e^{\pm u}$, and $e^{-tH_0}$ acting on fixed data of that weight simply attaches scalar factors of norm at most one. This justifies (5) and the use of the weighted time norms.

Choose $\zeta$ with $e^{-\tau\zeta}=\lambda e^{-c(\tau)}$ so that $v(t)=e^{\zeta t}k(t)$ is periodic. Suppose $\Re\zeta<6$. In the periodic inverse for $v$ the kernel is now $e^{-(C/2-\zeta)[t-s]_\tau}/(1-e^{-(C/2-\zeta)\tau})$, of integral absolute value at most $1/(C/2-\gamma)$ with $\gamma=\max(0,\Re\zeta)$. Split $v$ into fundamental squares of $\widehat W$ norm $l$ and remaining nonconstant labels of norm $h$. The corresponding kinetic energies are 6 and at least 9. As in the [Hamiltonian comparison](WILSON_SPIN_GRADIENT.md#6-all-eigenvectors-and-algebraic-simplicity), multiply each output block bound by $1-2\gamma/C$. Use the gain for two square inputs on $u_1,v_l$, this time with the **unaveraged** fraction $161/208$ since $v_l$ has arbitrary time dependence. This yields
$$
 (1-\gamma/6)l+(1-\gamma/9)h
 \ \le\ \tfrac13\big(s-(1-161/208)F\big)l+\tfrac s3 h.
$$
For $l+h>0$ this gives (3), which is also automatic for $\Re\zeta\ge6$. For $l+h=0$ the initial vector is on the leading ray. In the generalized case take $\zeta=0$, which forces just this ray and rules out a nontrivial chain. Compactness of the transfer operator finishes the proof of (3).

## 5. Exponential weights and the gain from loss of spin

Here is a different estimate for longer times. Set $\omega_n=3n$ and $\Omega=\sum_e\omega_{n_e}$. Then $w_n\le\omega_n\le C_n$ and $\Omega\ge12$ for nonconstant gauge invariants. For $a\ge0$ use the instantaneous norms
$$
 \|u\|_{j,a}=\sum_{\mathbf n\ne0}\Omega(\mathbf n)^j e^{a\Omega(\mathbf n)}
             \|u_{\mathbf n}\|_{A_{\mathbf n}},\qquad
 X=M^{-1}\|u\|_{1,a},\qquad D_2=M^{-1}\|u\|_{2,a}\ge12X .
$$
We always take representatives modulo constants. Let $w=e^{-6a}$ and $\rho=(1+w)/2$.

At a derivative link with nonzero labels $n,m$, the marginal price in channel $\ell$ is $p_\ell|t_\ell|$ in the notation of [the fusion argument](WILSON_SPIN_GRADIENT.md#3-a-derivative-bound-uniform-in-both-spins). The positive and negative parts have equal total price, since $\sum p_\ell t_\ell=0$ by taking the normalized trace of the cross Casimir (each generator has trace zero). For $t_\ell>0$ one must have $\ell\le n+m-2$, since $t_{n+m}=-nm$. So at least six units of $\Omega$ are lost on this half. All other links have subadditive $\Omega$. For input total $J=\Omega(\mathbf n)+\Omega(\mathbf m)$ the output cost divided by the two exponential weights is bounded for the zeroth and first moments by the original derivative bound $\omega_n\omega_m/6$ times, respectively,
$$
                  \rho,\qquad [J+w(J-6)]/2=\rho J-3w.                \tag{6}
$$
The halves refer to the marginal **upper bounds**. Equality of the actual costs is unnecessary.

For cubic $u$ and arbitrary $k$, sum (6) to obtain
$$
 \|Q\Gamma(u,k)\|_{0,a}\le \rho X\|k\|_{1,a}/6,\qquad
 \frac{\|Q\Gamma(u,u)\|_{1,a}}{2M}
                 \le \rho XD_2/6-wX^2/4 .                           \tag{7}
$$
Indeed the local first moment at every link equals $X$ and the same moment with an extra factor of total $\Omega$ equals $D_2$. Use $C\ge\Omega$ in (4)–(5) for a varying $a$ to get the upper differential inequalities
$$
 \begin{split}
   \dot X&\le (a'-1/2+\rho X/6)D_2-w X^2/4,\\
   \frac{d}{dt}\|k\|_{0,a}&\le(a'-1/2+\rho X/6)\|k\|_{1,a}.
 \end{split}                                                        \tag{8}
$$
They follow termwise by norm differences, including at zeros by upper right derivatives. For a difference of two solutions of (4), (5) holds with their average as the drift.

## 6. A closed trajectory of the weight

Choose $0\le d<1/\sqrt 2$. Define
$$
 \begin{gathered}
 z_0=1-d,\quad z_1=1+d,\quad w_0=1-2d^2,\quad \rho_0=(1+w_0)/2,
 \quad \ell=1/2+3 w_0/8,\\
 T_c=\frac{8}{3\sqrt2}\operatorname{atanh}(\sqrt2 d)<\tau,\qquad
 z_\tau=\ell+(z_1-\ell)e^{6(\tau-T_c)}.
 \end{gathered}
$$
**Second condition.** It suffices that
$$
      |g|<\frac{w_0^2}{8}\left(\frac1{z_0}-\frac1{z_\tau}\right).
                                                                         \tag{9}
$$
Then (1) holds with
$$
 G=6(\tau-T_c)-\frac{\rho_0}{\ell}
          \log\frac{(z_\tau-\ell)z_1}{(z_1-\ell)z_\tau}>0.              \tag{10}
$$

For the first part, take $z$ from $z_0$ to $z_1$ by
$$
 w=1-2(1-z)^2,\qquad \dot z=3w/4,\qquad a=-\log(w)/6,\qquad X_*=3/z.
$$
Integration gives exactly $T_c$. Here $a'=1/2-\rho X_*/6$ and $\dot X_*=-wX_*^2/4$. Thus at the barrier $X_*$ the $D_2$ coefficient vanishes and the first equation of (8) gives the required comparison. For the remaining time hold $a=a_0=-\log(w_0)/6$ and take
$$
    z=\ell+(z_1-\ell)e^{6(t-T_c)},\qquad X_*=3/z .
$$
Now $z\ge z_1\ge\rho_0$, so the coefficient is nonpositive at the barrier. Inserting $D_2\ge12X$ there gives exactly $\dot X_*=-6X_*+(1+3w_0/4)X_*^2$. The weight $a$ is continuous, returns to $a_0$ and stays nonnegative. The kick increases $X$ by at most $24|g|/w_0^2$. Condition (9) fits this into the difference between the initial and terminal barriers.

For either phase the coefficient in the second equation of (8) is nonpositive on the prescribed ball. During the last phase, integration using $\|k\|_{1,a}\ge12\|k\|_{0,a}$ gives contraction by $e^{-G}$ with
$$
                      G=\int_{T_c}^{\tau}6(1-\rho_0/z(t))\,dt .
$$
The integrand is positive in the interior. Direct integration gives (10).


## 7. Existence, regularity and application to every eigenvalue

We justify the use of (8) with infinitely many labels. Choose $\epsilon>0$ so small that the kick still fits when $a_0$ is increased by $\epsilon$. On the entire evolution first use the larger weight $a+\epsilon$. This decreases $w$ by $\Delta w\ge0$. The change in the first right side of (8), comparing the coefficients at fixed $X,D_2$, is
$$
              -\Delta w\, X D_2/12+\Delta w\,X^2/4\le0 .
$$
Here one uses $D_2\ge12X$. The same barriers work. Use as initial data before a kick the closed ball $M^{-1}\|f\|_{1,a_0+\epsilon}\le3/z_\tau$ in the subspace with spatial symmetries.

Truncate (4) to $\Omega\le N$ by projecting the initial data and nonlinear output, with $N\ge12$. The projection respects all the symmetries and can only decrease the nonlinear norm bounds. For each finite system (8) proves $X\le X_*$ with the larger weight and continuation to $\tau$. For example the right side with $D_2$ frozen at its instantaneous value is locally Lipschitz in $X$ with locally bounded coefficient in finite dimension. At $X=X_*$ the second phase comparison needs $D_2\ge12X_*$, which holds whenever $X\ge X_*$. Apply the positive-part Grönwall inequality on each phase.

Each fixed coefficient and its time derivative are bounded uniformly in the cutoff at fixed $L$ by the equation and (7). Extract a subsequence converging on all finite label sets uniformly in time. The reserve of $\epsilon/2$ gives uniformly summable tails in all fixed polynomial moments at $a(t)+\epsilon/2$, by bounding the tail using $\sup_{x>N} x^j e^{-\epsilon x/2}$. Thus the integral equation passes to the limit, including its quadratic term by the bilinear bound. The limit satisfies the full barrier at $a+\epsilon$ by finite sums and then monotone convergence. Equations (4) without the endpoint condition and the normalized exponential heat formula hold for these initial data. Uniqueness follows from that formula. Two logarithms of the same nowhere zero function differ by an integer multiple of $2\pi i$ constant by continuity, and the mean-zero representative is unique.

The time-$\tau$ map including the kick preserves the ball. The ball is complete in the weaker metric $\|f-h\|_{0,a_0}$, since its defining bound is closed by testing finite subsets of labels. By the second equation of (8) with the unshifted weight the map contracts this metric by $e^{-G}$. The reserve justifies differentiation by uniformly summable series on each piece, or integration of the termwise norm differences. Thus Banach's theorem supplies a fixed $f$ and (4) holds with both endpoints. The exponential again gives an eigenvalue $\lambda_*=e^{c(\tau)}$.

For eigenvectors and first generalized vectors use the explicit $k(t)$ of §4. They have the needed extra decay since $a(t)\le a_0$, $f$ has the reserve at $a_0$, and $e^{\pm u(t)}$ have the reserve at the instantaneous weight by the algebra inequality with subadditive $\Omega$. The heat term applied to $e^{u(0)} k_0$ has the reserve at $a_0$ throughout. Accordingly the contraction bound for (5) applies without symmetry of $k$, proving (1) and simplicity as in §4. At each coupling satisfying a strict bound the eigenvalue is holomorphic locally, by integrating the resolvent on a small isolating circle and using its Neumann series. Simplicity and strict dominance identify the branches on overlaps.


## 8. Reproducible values

The table gives disks in the complex $g$ plane with strict lower bounds on the **per-step** exponent in (1). The first seven rows use (3), the rest (9)–(10).

| $\tau$ | $\lvert g\rvert$ at most | $d$ in §6 | $G$ greater than |
|---:|---:|---:|---:|
| 0.0001 | 0.00004047 | — | 0.00001059 |
| 0.01 | 0.00398 | — | 0.002388 |
| 0.05 | 0.01858 | — | 0.007739 |
| 0.1 | 0.03384 | — | 0.011495 |
| 0.2 | 0.0554 | — | 0.021054 |
| 0.25 | 0.06258 | — | 0.017183 |
| 0.4 | 0.07493 | — | 0.032691 |
| 0.5 | 0.08807 | 0 | 0.965209 |
| 0.75 | 0.11535 | 0.027 | 1.995622 |
| 1 | 0.1274 | 0.086 | 2.820731 |
| 1.5 | 0.1337 | 0.135 | 5.195723 |
| 2 | 0.13415 | 0.14 | 8.129014 |

At $\tau=1$ with $r_1=16,r_2=9,c=1/10$ the excess in §2 is greater than $0.20459$. Both rates occur among the actual quadratic outputs. The [192-bit Arb evaluations](data/wilson_spin_kicks.json) include a check by separately integrating on either side of the maximum time, and two forms of (10). The [script](scripts/wilson_spin_kicks.py) checks 2,080 positive spin pairs and 141 points of the barrier identities in exact arithmetic.

~~~sh
python3 -B scripts/wilson_spin_kicks.py | cmp - data/wilson_spin_kicks.json
~~~

The [24 Lean lemmas](UnifiedTheory/Audit/WilsonSpinKicks.lean) and [axiom checks](scripts/CheckWilsonSpinKicks.lean) cover scalar deductions including the first moment, critical motion and reserve. The operator, representation and limiting arguments above are mathematical proofs for review.

