# Time offsets that retain every fixed positive energy band

31 December 2026 · Finite proof for review · [Sign moments and entropy](WILSON_ALIGNMENT_TIME.md) · [Exact coefficient checks](scripts/check_wilson_alignment.py) · [Record](data/wilson_alignment.json)

The [variable-response calculation](WILSON_DYNAMICS_FILTER.md) allows the lower band response to decrease with the lag, giving stronger rates under that choice.

## 1. Result and limitation

Use the ordinary periodic $SU(2)$ Wilson law and the paired time slots of [the entropy proof §4](WILSON_ALIGNMENT_TIME.md#4-what-would-force-a-mass-gap). There are $M=2n$ slots on the time circle. Every slot produces one private sign. In each pair the first slot is reflected, the second is unreflected, and their facing gap is $t$. Write $U,V$ for the two lists, $I(U,V)$ for their mutual information in nats, $\mathsf P$ for the joint law and $\mathsf U$ for the uniform law. The same bounded reading $F$ of width $w$ is used throughout.

For sufficiently large integer $t$ there is an explicit real linear combination of translates of $F$ in a slot of width $W\le w+t/32$, with coefficient absolute sum at most one, such that
$$
   \boxed{\displaystyle
    \frac{I(U,V)}M\le
    \frac{D_{\rm KL}(\mathsf P\Vert\mathsf U)}M
              \le C\exp(-c\sqrt t).}                                \tag{1}
$$
The finite estimate holds for all spacings, space sizes, coefficients and numbers of slots that fit, with every free gap at least $t$. Constants are independent of these choices. For any $u>0$ the transfer multiplier is bounded below uniformly on $[u,\infty)$ by a strictly positive constant depending only on $u$. Thus (1) preserves sensitivity to a fixed positive band even as the order grows.

Section 4 shows that the exponent $1/2$ cannot be improved uniformly over positive transfers by any such bounded temporal filter retaining a fixed energy. This limitation holds even for the mutual information per bit with many pairs. It leaves open improved estimates that use the specific dynamics of the four-dimensional gauge theory.

## 2. Interpolation with bounded coefficients

Put $l=\lfloor\sqrt{t/128}\rfloor\ge1$, $d_0=1$ and $d_j=4j^2$ for $1\le j\le l$. Put $W=w+d_l$. Use the Lagrange coefficients for evaluation at zero,
$$
      a_j=\prod_{0\le h\le l,\ h\ne j}\frac{d_h}{d_h-d_j},
      \qquad
      G=\frac14\left(F-\sum_{j=0}^l a_j\tau_{d_j}F\right).          \tag{2}
$$
Here $\tau_s$ translates a width-$w$ mark forward by $s$ physical units inside its slot. This formula cancels polynomials in $s$ through degree $l$, including the constant. In particular the sign with conditional mean $G$ has zero ordinary mean. To check its range, use
$$
 \begin{aligned}
   0<a_0&=\prod_{h=1}^l(1+1/(4h^2-1))\le e^{1/2}<2,\\
   |a_j|&=\frac{2(l!)^2}{(4j^2-1)(l-j)!(l+j)!}
            \le\frac2{4j^2-1}\quad (j\ge1).
 \end{aligned}
$$
The formula follows by factoring $h^2-j^2$. The series of $1/(4j^2-1)$ telescopes to $1/2$, so $(1+\sum_j |a_j|)/4\le1$. The extra node at $1$ supplies the summable factor in the second line.

Use the same polydiscs as in [the moment estimate §2](WILSON_ALIGNMENT_TIME.md#2-all-mixed-moments-with-the-number-of-slots-allowed-to-grow) around arbitrary real shifts in $[0,d_l]$. The fixed marks still have width $w$ and all slots retain their exterior gaps. For each selected mark apply the interpolation remainder bound
$$
   \left| f(0)-\sum_j a_j f(d_j)\right|
       \le \frac{\prod_j d_j}{(l+1)!}
                      \sup_{0\le s\le d_l}|f^{(l+1)}(s)|.
$$
For a complex-valued function take the real part after rotating its error to the positive axis, then use the real remainder formula. Iterate in different variables by commuting remaining linear functionals with differentiation. Mixed Cauchy estimates cancel the factorials.

In the notation of the moment estimate, writing $r_i$ for nearest index distance to avoid conflict with $d_j$, this gives for every subset of size at least two
$$
 \left|\mathbb E\prod_{i\in S}\sigma_i\right|
    \le\prod_{i\in S} A r_i^{-(l+1)},\qquad
 A=\tfrac14(8/t)^{l+1}4^l(l!)^2
   \le \frac2t (32l^2/t)^l\le\frac2t\,4^{-l}.                       \tag{3}
$$
The explicit connected-component bound (4) of [the entropy proof](WILSON_ALIGNMENT_TIME.md#3-summing-the-squared-coefficients) has $R=2\sum_{h\ge1}h^{-2(l+1)}\le4$ and $x=eRA^2$. It gives (1) with a constant times $A^4$ on the right. The product-marginal estimate (7) there also applies, since $eRA^2/2^{2(l+1)}\le1/2$ for large $t$. These are explicit bounds valid as $l$ grows.

## 3. The energy response

Write
$$
       h_l(s)=\frac{1-\sum_{j=0}^l a_j e^{-d_j s}}4 .
$$
For independent exponential variables $X_j$ of rates $d_j$, and $s\ge0$,
$$
             4 h_l(s)=\Pr\!\left(\sum_{j=0}^l X_j\le s\right).       \tag{4}
$$
Indeed, integrating the left side against $v e^{-vs}$ on $[0,\infty)$ for $v>0$ gives $1-\sum_j a_j v/(v+d_j)=\prod_j d_j/(v+d_j)$. The equality is partial fractions at the distinct poles, using $\sum_j a_j=1$. The right side has the same transform by independence, so the continuous functions agree. Equivalently one can convolve the exponential densities successively.

Since $\sum_j 1/d_j<\infty$, the infinite sum is finite almost surely. For every $u>0$ it has positive probability of being at most $u$. Choose a tail with mean below $u/4$ and apply Markov at $u/2$. Independently, the finite initial terms can each be small enough that their sum is at most $u/2$. Consequently
$$
     \inf_{l\ge1,\ s\ge u} h_l(s)
       \ \ge\ b_u:=\tfrac14\Pr\!\left(\sum_{j\ge0}X_j\le u\right)>0 .
$$

Use the energy notation of [the same paired calculation](WILSON_ALIGNMENT_TIME.md#4-what-would-force-a-mass-gap). For a right-facing insertion $B$ with corresponding filter in (2), the filtered matrix element is $B_{ij} e^{-d_l E_j} h_l(E_i-E_j)$. Reflection and the unused part of the time circle give the paired sign correlation
$$
       c(t)=\sum_{i,j}p_j e^{2wE_j}|B_{ij}|^2
             e^{-t(E_i-E_j)} h_l(E_i-E_j)^2 .                        \tag{5}
$$
This includes both signs of the energy difference. The probability representation is needed only on positive differences.

Suppose the [positive detector band (8)](WILSON_ALIGNMENT_TIME.md#4-what-would-force-a-mass-gap) holds with weight at least $b$ in $[u,a)$, $0<u<a$. By (5) and the product-marginal estimate,
$$
       \frac{b^2 b_u^4}{8}e^{-2at}
              \le \frac{I(U,V)}M\le C e^{-c\sqrt t}.                \tag{6}
$$
For $t\sim(\alpha/2)\log P$ the upper side is smaller than every fixed inverse power of $\log P$, but larger than every fixed $P^{-\delta}$, $\delta>0$, at sufficiently large $P$. Under the stated reconstruction and band hypotheses for every $a>m$, a bound $I(U,V)/M\le P^{-\delta+o(1)}$ on the ordered witnesses would give $m\ge\delta/\alpha$. The upper side of (6) is consistent with $m=0$.

## 4. A limit of bounded temporal filters

Consider **any** real linear combination of translates with delays $s_j\ge0$, coefficients $\gamma_j$ of absolute sum at most one, and
$$
   h(z)=\sum_j\gamma_j e^{-s_j z},\qquad
                   |h(a)|\ge\eta>0
$$
at one fixed energy $a>0$. The combination can vary with $t$. We may take $\eta<1$ by reducing it. The delays are finite in number at each $t$ and the slots are large enough to accommodate them. We will produce, at each sufficiently large $t$, a symmetric positive two-state transfer for which
$$
                   I(U,V)/M\ge c_1 e^{-C_1\sqrt t}                 \tag{7}
$$
for all numbers of equally paired slots as above. Here $c_1,C_1$ depend on $a,\eta$ alone. In particular the uniform estimate (1) is sharp in its power of $t$ for this general class of transfer arguments.

### Finding a slow rate at which the filter responds

Since $|h|\le1$ on the right half-plane, for $0<r<a$ one has
$$
       \max_{r/2\le s\le r}|h(s)|\ge \eta^{\pi a/r}.                \tag{8}
$$
For a proof, let the maximum be $B$ and set $d=r/2$. On the open right half-plane consider $g(z)=h(d+\sqrt{z^2+d^2})$ with the square root of positive real part. The branch is analytic there since $z^2+d^2$ avoids the nonpositive real axis. The function has modulus at most one. On the imaginary boundary from $-id$ to $id$ the argument of $h$ lies in $[d,2d]$, giving modulus at most $B$.

At $x=\sqrt{(a-d)^2-d^2}>0$ we have $g(x)=h(a)$. Map the unit disk to the half-plane by $z=x(1+\zeta)/(1-\zeta)$. On its boundary the fraction of angle sent to the indicated segment equals
$$
     \omega=\frac2\pi\arctan(d/x)
            =\frac2\pi\arcsin\!\left(\frac d{a-d}\right)
            \ge\frac r{\pi a}.
$$
Apply the submean inequality at the origin to the log modulus of the composed function, truncated below at $-L$. Pass to the unit boundary by bounded convergence and then send $L$ to infinity. This gives $\log\eta\le\omega\log B$ and proves (8). The maximum is positive since the analytic function is nonzero at $a$.

Take $r=t^{-1/2}$, and choose a maximizing rate $\lambda\in[r/2,r]$. For the two-state semigroup $Q_s=\Pi+e^{-\lambda s}(I-\Pi)$ with uniform projection $\Pi$, take $F$ to be the spin $\pm1$ at the left end of its width-$w$ mark. Use the prescribed real linear combination in each slot, reflected on the first side. The ground-to-excited term in the paired formula (5), with $h_l$ replaced by $h$, gives
$$
       c(t)\ge \tfrac12 e^{-\lambda t}|h(\lambda)|^2
              \ge \tfrac12 e^{-C_0\sqrt t},
       \qquad C_0=1+2\pi a\log(1/\eta).                            \tag{9}
$$
The factor $1/2$ bounds the ground probability from below on any period. Individual signs are fair by spin symmetry. No zero-sum condition on $\gamma_j$ is needed here.

### Keeping a positive fraction of many pairs

Choose a fixed integer $R_0$ with $(2R_0-1)/2>2C_0$. If $n\ge R_0$, retain $J=\lfloor n/R_0\rfloor$ pairs at indices $1,1+R_0,\dots,1+(J-1)R_0$. These have cyclic separation at least $R_0$ pairs, including the seam. If $n<R_0$, retain one pair. In either case $J\ge n/(2R_0)$. Write $U',V'$ for the retained lists.

For $J\ge2$ the gaps between slots in either single retained list are at least $(2R_0-1)t$. Relative to independent stationary spin paths on these slots, the periodic path density is
$$
   \frac{\prod_{j=1}^J(1+x_j y_{j+1} e^{-\lambda g_j})}
        {1+e^{-\lambda P}},
$$
where $x_j$ is the last spin of slot $j$, $y_{j+1}$ the next first spin and $g_j$ the intervening free time. This follows directly by dividing the gap transition probabilities by the independent entry probabilities $1/2$. Under the independent paths the output signs are independent and fair. The same upper density bound survives observation using private coins. Consequently each list has entropy deficit relative to its uniform law at most $J e^{-(2R_0-1)\sqrt t/2}$. For $J=1$ each deficit is zero.

The joint deficit of the retained pairs is at least $J c(t)^2/2$ by the uniform comparison (6) in [the time proof](WILSON_ALIGNMENT_TIME.md#4-what-would-force-a-mass-gap). Subtract the two marginal deficits and apply data processing to obtain
$$
 I(U,V)\ge I(U',V')\ge
       J\left(\tfrac18 e^{-2C_0\sqrt t}
                     -2 e^{-(2R_0-1)\sqrt t/2}\right).
$$
This proves (7) for sufficiently large $t$.

The two-state model changes with $t$. This is an obstruction to a bound uniform over transfers, and makes no claim about the Wilson spectrum. A stronger estimate along the actual four-dimensional trajectory would have to exclude the corresponding persistence of slow degrees of freedom or exploit additional structure.

## 5. Scope of the checks

The [script](scripts/check_wilson_alignment.py) uses rational arithmetic on eight sets of nodes through $l=100$. It checks the absolute coefficient bound, 191 positive-degree cancellations, constant cancellation, 32 partial-fraction evaluations and the factorial upper bound. High-precision comparisons at 24 energies test (3) for the ground-source correlation on two states. These are finite checks. The interpolation, analytic and entropy arguments above are mathematical drafts for independent review.
