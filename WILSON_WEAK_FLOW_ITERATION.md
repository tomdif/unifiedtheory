# Weak force comparison at any fixed power below $b$

29 December 2026 · Proof for review · [Higher orders](WILSON_HIGHER_FLOW_ORDERS.md) · [Oscillation](WILSON_SMOOTHED_OSCILLATION.md)

## 1. Assumptions on the working cube

Let $0<\sigma<1/4$ be fixed and set
$$
 B=\sqrt b,\quad g=B^{-1},\qquad
 \omega=\sigma/1000,\qquad \chi=\sigma/4,\qquad
 N=\lceil 64/\sigma\rceil,\qquad 1\le H_*=2^T\le C B^{2-\sigma}.
$$
Use the Wilson law in an open cube with the external links held fixed in the internal integration formula. All bounds in probability norm, including for conditional expectations given external information $\mathcal E$, use the full law. We assume a rooted Coulomb chart on a sufficiently large fixed multiple of $H_*$ on which
$$
                    a=d^*\Psi,\qquad |a|,|\Psi|\le B^\omega .        \tag{1}
$$
As before the chart must allow smooth cutoffs equal to one outside events of probability smaller than every fixed inverse power of $B$, with polynomial bounds for each fixed derivative order. For example it suffices that the link and canonical primitive sup bounds hold with exponent $\omega/2$ outside such events, by [the inverse derivative proof](WILSON_LARGE_FRAME_DERIVATIVE.md#3-raw-derivatives-on-the-large-chart). No signed averages or other probability input at this radius are assumed. We will obtain these rough charts from smaller cubes in [the induction](WILSON_EXTENDING_THE_CHARTS.md).

Use the sums of orders through $N$ for the force $F_s$ and mark $f_s$, and the definitions $R_s,R_s^f,E_s,K_s,k_s$ from [the previous finite iteration](WILSON_FUTURE_ERROR_ESTIMATE.md#1-sizes-and-residuals). In particular
$$
             E_s=F^{\rm ex}(a)-F_s(Y_s),\qquad
                K_s=\nabla F_s(Y_s)\,\dot C_s .
$$
The right-hand force in the first formula is in the transverse chart with the exact Haar and gauge determinant terms.

## 2. Size of the operators and remainders

Use $\|\cdot\|_\infty$ for the maximum on all relevant sites and colors, or for matrices the maximum of the absolute row sums. All such sites lie on cubes of side $O_{\sigma}(H_*)$ with room for the fixed number of insertions. Write $r=2^s$ and $O_p$ for every fixed finite moment. On the smooth chart including cutoffs,
$$
 \begin{aligned}
   \|F_s(Y_s)\|_\infty&=O_p(B^{-\chi}r^{-3}),&
   \|K_s\|_\infty&=O_p(B^{-\chi}),\\
   \|R_s(Y_s)\|_\infty&=O_p(B^{-16} r^{-3}),&
   |R_s^f(Y_s)|&=O_p(B^{-16} r^{-4}),\\
   \|k_s\|_\infty&=O_p(B^{3\omega}/r),&
   \left|\sum_{n=1}^N g^n\bar f_n(s)(Y_s)\right|
                  &=O_p(B^{-\chi} r^{-4}) .                         \tag{2}
 \end{aligned}
$$
Here each $\bar f_n$ excludes its constant. The maxima in (2) are spatial. No supremum in continuous Gaussian time is taken.

Indeed at scale $r$ the random input lies in a random multiple of $\mathcal B_r^*$ whose fixed moments cost at most $C_p B^\omega$, by [the covariance and primitive argument](WILSON_THREE_FREE_SLOTS.md#2-covariance-inputs). For a positive order $n$ we have
$$
  B^{-n} r^{\lfloor n/2\rfloor}
               \le C_N B^{-\sigma n/2},\qquad
   -\sigma n/2+(n+2)\omega<-\chi n .
$$
By [the higher order bounds (1)](WILSON_HIGHER_FLOW_ORDERS.md#1-bounds-at-arbitrary-fixed-order), these powers pay for all field slots and logarithms. The absolute row estimate (2) of the mixed norm argument applies to the derivative times the shell covariance. For the mark at order zero one may use the two field factors and absorb logarithms into the third power of $B^\omega$. The residuals have only product terms of total degree $n>N$ in $g$, since all lower orders cancel by the polynomial equations. Their corresponding bounds before evaluating at $Y_s$ use the same floor inequality with summed degrees. Their field degrees are at most $n+2$. Hence they contribute at most $C_p B^{-\chi(N+1)}$ times the displayed powers of $r$, since $N$ is fixed and $\chi N\ge16$. This proves (2).

## 3. Weak estimate with a specified test norm

Let $p>1$, $p'=p/(p-1)$. For a polynomial row $w$ of the later fields at times at least $s$, let $W=\sum_e |w_e|$ including colors. Use the fixed polynomial size and degree conventions of [the interpolation proof](WILSON_FUTURE_TEST_IDENTITY.md#3-integrated-error-equation). Then
$$
 \boxed{\displaystyle
 |\mathbb E[w E_s]|\le C_{p,\sigma}
     \big(B^{-12}+B^{-2+2\omega}H_*^{-3}\big)
                   \|W\|_{p'}+O(B^{-\infty}).}                     \tag{3}
$$
For a conditional version the $L^p$ norm of $\mathbb E[w E_s\mid\mathcal E]$ is bounded by the same right side with $\|W\|_{2p}$ in place of $\|W\|_{p'}$. In (3) no higher moment of $W$ is used for the nonnegligible terms.

To prove (3), expand the weak equation (2) in [the interpolation proof](WILSON_FUTURE_TEST_IDENTITY.md#3-integrated-error-equation) through $N$ matrices. At each stage only the new earlier factor is differentiated. The absolute row sum of the accumulated test is bounded by $W$ times the product of the matrix norms in (2). Use Hölder with $p'$ on $W$ and $p$ on the entire other product. The latter is bounded using higher fixed moments in (2), since $N$ is fixed. For a conditional version use conditional Jensen and Hölder with $2p$ on each part. The initial error at each branch, by [the rough chart estimate (2)](WILSON_HIGHER_FLOW_ORDERS.md#2-approximating-the-exact-force-on-a-rougher-chart), is at most
$$
 C_N\ell^{C_N}\left(B^{-N-1+(N+2)\omega}
                                 +B^{-2+\omega}H_*^{-3}\right).
$$
Each integrated inhomogeneous term uses $O_p(B^{-16})$ in (2). The last $E$ after $N$ matrices has maximum $O_p(1)$ by the initial error, the order bounds at time zero and (2). It is multiplied by a product bounded by $C_{N,p} B^{-\chi N}$. The $N$ time integrals cost at most a fixed logarithmic power, absorbed in the slack in (3). The arbitrary power loss from cutoff complements is negligible by the fixed-degree assumptions. Thus (3) follows, with the supports enlarged by a sufficient fixed factor depending on $N$.

This proof leaves all dependence on $p$ in the constants. The preliminary exponent $\omega$ need not shrink with the moment requested for an oscillation.

