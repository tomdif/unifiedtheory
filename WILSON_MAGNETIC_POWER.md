# A power for the physical magnetic doublet splitting

26 December 2026 · Conditional proof for review · [Electric sectors and preliminary comparison](WILSON_TWISTED_CHARGES.md) · [The rank-four rate](WILSON_TWIST_RATE.md) · [Dyadic scale](WILSON_DYADIC_SCALE.md)

## 1. Result and interpretation

Assume the analytic and geometric estimates used in the first two links. Take the limiting periodic Wilson spectrum in nonzero magnetic flux $m$ on the spatial rectangle $sX$. Write $r_{m,e,j}$ for the decreasing entries of the bulk-subtracted transfer per unit **physical** time in electric flux $e$. Use
$$
 \beta=\frac{11}{3\pi^2}\log(1/s),\qquad
 \gamma_m(s,X)=\log(r_{m,0,0}/r_{m,m,0}),\qquad
 \Delta=s\gamma_m(s,X).
$$
Then as $s\downarrow0$ we obtain
$$
 \boxed{\displaystyle
        \Delta=\exp[-(\pi^2+o(1))\beta]=s^{11/3+o(1)},\qquad
        \gamma_m(s,X)=s^{8/3+o(1)}.}                                  \tag{1}
$$
The errors in the exponents are uniform over compact positive spatial shapes $X$, compact scale parameters $u$, and the seven nonzero $m$. By [the limiting list](WILSON_TWISTED_CHARGES.md#2-projection-without-a-loss-in-the-multiplicities) this is the first excitation in the magnetic box, and the rest of the levels are at least $g/s$ above the ground for some $g>0$.

For the same spatial magnetic matrix $M$ and every $\epsilon>0$, uniformly at all clocks $L\ge\epsilon\beta$ in units of $s$,
$$
 \frac{F_{M,a}(s,X,L)}{F_{M,0}(s,X,L)}=
 \begin{cases}
    1+O(e^{-c_\epsilon L}) & a\cdot m=0,\\
    \tanh(L\Delta/2)\,(1+O(e^{-c_\epsilon L})) & a\cdot m=1 .
 \end{cases}                                                          \tag{2}
$$
In particular the rank-four ratio has log $-(\pi^2+o(1))\beta$ throughout $L_0\le L\le K\beta$ for any fixed $L_0,K>0$. In (2) the $\Delta$ is the actual splitting, not just the power approximation in (1).

The physics question of splitting by charge-$1/2$ configurations for $m=(1,1,1)$ was studied by the [RTN Collaboration](https://arxiv.org/abs/hep-lat/9302007). We use no simulated spectrum or instanton-gas ansatz. The result here is a conditional mathematical deduction about the limiting traces. It supplies neither a prefactor nor logarithmic corrections to (1). The shrinking spatial box and the nonzero magnetic flux matter. In particular a small energy difference in (1) is not an upper bound on an excitation over the ordinary vacuum on $\mathbb R^3$.

## 2. An exponential estimate for differences of spectral determinants

Use $w_{e,j}=e^{-\Theta_m}r_{m,e,j}^{\,s}$ and the two spectral functions from [the preliminary comparison §3](WILSON_TWISTED_CHARGES.md#3-from-a-finite-range-of-powers-to-exponentially-close-levels),
$$
       T_e(L)=\sum_j w_{e,j}^{\,L},\qquad
       P_e(z)=\prod_j(1-z w_{e,j}).
$$
The first sums $T_e(1)$ are uniformly bounded and the largest entries of the full list are $w_{0,0},w_{m,0}\to1$, in that order. All other entries are $\le q_0<1$. The exact identity
$$
   T_e(L)-T_{e+m}(L)=
       \tfrac14 e^{-L\Theta_m}\sum_{a\cdot m=1}(-1)^{a\cdot e}F_{M,a}
                                                                         \tag{3}
$$
and [the short-time rate (1)](WILSON_TWIST_RATE.md#1-result) give
$$
          |T_e(l)-T_{e+m}(l)|\le e^{-\pi^2\beta+o(\beta)}
           \qquad (1\le l\le D=\lfloor A\beta/\log\beta\rfloor)
$$
for every fixed $A$. Take $A>\pi^2$. In the coefficient argument of the preliminary comparison the cost on every fixed disk of using these $D$ moments is $\exp(O(D))=e^{o(\beta)}$. More explicitly the Taylor series for $\log P_e$ uses $-T_e(l)/l$ at degree $l$. Truncate at $D$, exponentiate on a sufficiently small fixed disk, and use the Cauchy estimates there for differences of coefficients through degree $D$. The exponential of each truncation is uniformly bounded there by the trace at one. The remaining coefficients on any fixed disk cost $\exp[-D\log D+O(D)]=e^{-A\beta+o(\beta)}$ by the factorial majorant. Thus
$$
   \sup_{|z|\le R}\bigl(|P_e-P_{e+m}|+|P_e'-P_{e+m}'|\bigr)
                       \le e^{-\pi^2\beta+o_R(\beta)}                 \tag{4}
$$
for every fixed $R$, using one larger disk for the derivatives. This comparison retains the rate without dividing it by the number of levels.

At $z=1/w_{0,0}$ we have $P_0(z)=0$ and $P_m(z)$ equals $1-w_{m,0}/w_{0,0}$ times a product bounded below by a fixed positive constant. Indeed each other ratio is bounded away from one and their sum is bounded. As $\Delta\to0$, (4) gives $\Delta\le e^{-\pi^2\beta+o(\beta)}$.

## 3. Reverse estimate at a long clock

Choose a fixed $K$ with $K|\log q_0|>\pi^2+1$. Use $L=K\beta$ in (3) with $e=0$. All four terms have positive sign, and [the long-cylinder bound (2)](WILSON_TWIST_RATE.md#1-result) gives
$$
                  T_0(L)-T_m(L)\ge e^{-\pi^2\beta-o(\beta)}.
$$
The contribution in absolute value from the remaining levels of those sectors is at most $C q_0^{L-1}$ by the trace at one. Hence
$$
       e^{-\pi^2\beta-o(\beta)}
           \le w_{0,0}^{\,L}(1-e^{-L\Delta})\le e^{o(\beta)}L\Delta .
$$
This proves the reverse exponent. Since $\pi^2\beta=(11/3)\log(1/s)$ the conversion to physical energy subtracts one from the power. This proves (1).

## 4. Suppressing higher pairs at all the stated clocks

For $a\cdot m=0$ the two largest weights enter with the same sign as in the denominator, and the errors are bounded by $C q_0^{L-1}$. For $a\cdot m=1$ the leading contribution to $e^{-L\Theta_m}F_{M,a}$ is
$$
               w_{0,0}^{\,L}-w_{m,0}^{\,L}
                    =w_{0,0}^{\,L}(1-e^{-L\Delta}).
$$
At small $\epsilon$ the crude absolute error from the remaining states at $L=\epsilon\beta$ need not be smaller than this. In that numerator the remaining terms occur as signed **differences of pairs** $T_e-T_{e+m}$, with the two leading weights omitted. We estimate each difference by (4).

Fix $q_0<b_0<1$ and $0<a_0<b_0/4$, with $a_0$ small enough that $(2a_0)^{L-1}\le C e^{-(\pi^2+1)\beta} b_0^L$ for $L\ge\epsilon\beta$. Choose a left endpoint $a_*\in[a_0,2a_0]$ separated by a fixed positive distance from every entry of all eight lists. This is possible since the number of entries $\ge a_0/2$ is bounded by a constant depending on $a_0$ by the first power sum. Take a right endpoint strictly between $q_0$ and $b_0$. Draw a thin rectangular contour in the right half-plane at these real endpoints and at fixed small imaginary heights, so $|\lambda|\le b_0$ on the contour. Its distance from all entries is bounded below uniformly for small $s$, since the two leading ones tend to one.

On this contour each $P_e(1/\lambda)$ is bounded away from zero. Factors with $w_{e,j}\le a_0/2$ cost at most $\exp(2T_e(1)/a_0)$ in the inverse modulus of their product, and there are boundedly many remaining separated factors. Thus the logarithmic derivatives of $P_e(1/\lambda)$ and $P_{e+m}(1/\lambda)$ differ by at most $e^{-\pi^2\beta+o_\epsilon(\beta)}$ by (4). The functions and their derivatives are uniformly bounded on the required compact sets by the first power sum. Integrate the difference of logarithmic derivatives against $\lambda^L/(2\pi\mathrm i)$, taking the branch real positive on the positive axis. By residues this bounds the difference of the enclosed sums with multiplicities by
$$
                        C_\epsilon b_0^L e^{-\pi^2\beta+o_\epsilon(\beta)}.
$$
Entries to the left contribute at most $C(2a_0)^{L-1}$. No division between colliding eigenvalues is necessary.

For $L\ge\epsilon\beta$ we have $1-e^{-L\Delta}\ge c\min(1,L\Delta)\ge e^{-\pi^2\beta-o(\beta)}$ by (1), and $w_{0,0}^{\,L}=\exp(o(1)L)$. The last estimates yield relative error $O(e^{-c_\epsilon L})$ in the numerator. In the denominator the ordinary tail bound suffices. Division gives (2). To obtain the log ratio through $K\beta$, take any sequence of lengths in the stated interval and pass to a subsequence on which $L/\beta$ converges. A zero limit uses (1) of the rank-four rate and $\log F_{M,0}=O(1+L)$ from the magnetic power sums. A positive limit uses (2) here. These alternatives give the uniform assertion.

One implication for interpreting finite-clock data is that $F_{M,a}/F_{M,0}$ for $a\cdot m=1$ tends to one at sufficiently large time even on a small magnetic box. The transition occurs on the scale $L\asymp1/\Delta$ in units of $s$. A limit in time at fixed spatial size cannot decide the sign of the large-volume mass gap.

