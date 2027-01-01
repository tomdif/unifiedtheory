# A larger error allowance on four equally spaced cuts

27 December 2026 (New York) · Conditional proof for review · [First rate](WILSON_CONSECUTIVE_CUTS.md) · [Absolute update bound](WILSON_ABSOLUTE_UPDATES.md) · [Motion estimate](WILSON_RARE_CUT_VELOCITY.md)

## 1. Statement

Use the same transfer, trace, reconstruction, and ordered limit assumptions as [the first four-cut criterion](WILSON_CONSECUTIVE_CUTS.md#1-the-one-estimate-still-required), with $b\ge1$ and now $\ell\ge512b$ a fixed integer. Time is measured in physical units, with $D$ ticks per unit and equal periods $P$. Use the complete spatial cuts at $0,\ell,2\ell,3\ell$, writing $I$ for the pair of end cuts and $X,Y$ for the successive inner cuts. Fix $0<\rho<1/2$ and let
$$
        \epsilon(P,D)=\sup_{|A(X,I)|\le1}
           \big[(1-\rho^2)\mathbb E\operatorname{Var}(A\mid I)
                      -\mathbb E\operatorname{Var}(A\mid Y,I)\big] .
$$
The supremum runs over all real readings bounded by one. A **sufficient open estimate on the ordinary Wilson family** is
$$
  \boxed{\displaystyle
       \limsup_{P\to\infty} P^{3/2}(\log(2P))^{9/2}\,
                \limsup_{D\to\infty}\epsilon(P,D)=0 .}             \tag{1}
$$
Then with $r=(1-\sqrt{1-4\rho^2})/(2\rho)$ the physical mass above the vacuum in the selected theory satisfies
$$
                       m_{\rm phys}\ge \ell^{-1}\log(1/r).         \tag{2}
$$
In particular the error may be $O(P^{-3/2-\delta})$ for **any** fixed $\delta>0$. This improves the previous sufficient power three to three halves. There is still a strict inequality on the upper correlation parameter, and (1) is unproved. In the following proof all mesh remainders are taken before the period grows.

## 2. Averaging absolute changes

Fix a real $|F|\le1$ on the small open box in [the first proof](WILSON_CONSECUTIVE_CUTS.md#2-movement-against-the-residual-of-the-updates), at times in $(\ell/4,\ell/3)$. For fixed $n\ge1$, take
$$
    f=\mathbb E[\Theta F\mid\mathcal X],\qquad
    g=\mathbb E[\tau_{n\ell}(F-\tau_1 F)\mid\mathcal X]
$$
on an interval of $m+2$ cuts $\mathcal X$ at spacing $\ell$ with $-1,0$ central. As there, $f$ uses $-1,0$, $g$ uses $n,n+1$, and $\langle f,g\rangle=C_F(n\ell)-C_F(n\ell+1)$. Put $R=\log(2P)$ and $\kappa=1-2\rho$. Use
$$
   m=\lceil C_2 R\rceil,\quad T=\lceil C_1 m R\rceil,\quad
   L=\lfloor m/3\rfloor,\quad k=\lceil 20 R/\log 2\rceil ,
$$
first choosing $C_1$ large enough that $e^{-\kappa T/m}\le P^{-10}$ and then $C_2$ large enough that $(2eT/(mL))^L\le P^{-10}$ for large $P$. The two central sites are at least $L$ from either extreme interior site. The whole grid fits in half the period.

Write $\mathcal P$ for the average single-site update of the interior cuts. For **every** real $|v|\le1$, [the gradient recursion](WILSON_FOUR_CUT_ANGLES.md#1-the-only-numerical-input) implies
$$
       \max_{1\le i\le m}\|D_i \mathcal P^T v\|_2
                      \le e^{-\kappa T/m} + 2\sqrt\epsilon/(\rho\kappa).
$$
Thus [the smoothing hypothesis (1)](WILSON_ABSOLUTE_UPDATES.md#1-a-smoothing-inequality) holds with $\eta=C_\rho(P^{-20}+\epsilon)$ by averaging the squares. Put $h=\mathcal P^{2T} f$ and $p_i=\|D_i h\|_1$ **including the two endpoints**. By (5) and (6) there,
$$
             \sum_i p_i \le C_\rho(P^{-10}+R^4\epsilon).             \tag{3}
$$
We still have the [estimate for the part lost in the updates](WILSON_CLOCK_TRANSPORT.md#2-a-stopped-interval-of-updates),
$$
        |\langle f-h,g\rangle|
                 \le 8r^n/\sqrt{1-4\rho^2}+C_\rho R\sqrt\epsilon.    \tag{4}
$$
No assertion about the variance of $h$ follows from (3).

## 3. Translation and the logarithmic powers

Use [the tick-by-tick translation proof](WILSON_CLOCK_TRANSPORT.md#1-translation-inequality) with fixed exterior reading $\tau_{n\ell}F$. Place the auxiliary end cuts at $110B$ ticks to either side of the moving site, with $B=\lfloor bD\rfloor$. This leaves all other observations on the complementary arc even during the physical unit of motion. Subtract the same original conditional projection in the before and after tests. The two values of the resulting test are the product of the exterior reading with the corresponding $D_i h$. Divide by two for a unit sup bound. The absolute means in [the rare-reading estimate (1)](WILSON_RARE_CUT_VELOCITY.md#1-rare-readings) are at most $p_i/2+o_D(1)$, since before discarding the exterior factor it has modulus at most one, and the partially shifted grid laws are within $o_D(1)$ in TV of a common full translation. The latter uses the original unweighted estimate for just one tick per cut. Each $p_i$ is at most one by the projection inequality in $L^2$.

Use the continuous increasing function $W$ in the rare-reading estimate. Sum the $D$ steps per site to obtain
$$
              |\langle h,g\rangle|\le C\sum_i W(p_i)+o_D(1) .
$$
Set $v_i=\max(p_i,P^{-10})$ and $S=\sum_i v_i$. Then $\log(e/v_i)\le C R$, and (3) and the pressure bound imply
$$
 \begin{aligned}
     S&\le C_\rho(R P^{-10}+R^4\epsilon),\\
     \sum_i W(p_i)
        &\le C_{\rho,b}\left[P^{3/2} R^{1/2} S
                            +P R^{1/2}(m+2)^{1/4} S^{3/4}\right].
 \end{aligned}                                                     \tag{5}
$$
The last line uses Hölder on $\sum_i v_i^{3/4}$. In the mesh upper limit (1) gives $S=o(P^{-3/2}R^{-1/2})$. The first term therefore vanishes and the second is $o(P^{-1/8} R^{3/8})$. Both (4) and (5) are uniform in the bounded readings at the given period.

Consequently the ordered upper limit of $|C_F(n\ell)-C_F(n\ell+1)|$ is at most $8r^n/\sqrt{1-4\rho^2}$ for every fixed $n$. The [same positive moment argument](WILSON_CONSECUTIVE_CUTS.md#3-restriction-to-one-open-box-is-sufficient) removes signed negative energies in the limit and then excludes $r^{1/\ell}<e^{-E}<1$. The [event test on one box](WILSON_THREE_PROBABILITIES.md) proves (2) under its stated hypotheses.
