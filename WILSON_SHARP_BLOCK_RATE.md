# Sharp weak rate for all bounded readings of touching Wilson blocks

28 December 2026 (New York) · Proof for review · [Deterministic rate](WILSON_GAUSSIAN_OVERLAP_RATE.md) · [Coefficient proof](WILSON_EXTERIOR_COEFFICIENT_LIMITS.md)

## 1. The result and its boundary convention

In the four-dimensional $SU(2)$ Wilson law take the $n^4$ boxes of [the block comparison](WILSON_CONDITIONAL_BLOCK_COMPARISON.md#1-geometry-and-conclusion), with fixed $n\ge2$, $B=\sqrt b\le w\le 2L$, $w/L\to c\in(1,2]$, $m=(n-1)L+w\le B^{1+1/2000}$ and periods greater than $400m$. Take **all links touching the sites** of each box, denoted $F_i$, with $F=\bigcup_i F_i$. Let $P_U$ be conditional expectation off $U$, $D_U=1-P_U$ and
$$
       V_F(g)=\|D_F g\|_2^2,\quad K_B=\sum_i D_{F_i},\quad
                          E_B(g)=\langle g,K_Bg\rangle .
$$
Use the true law including the exterior. The optimal asymptotic coefficient in each of the following inequalities is the same [deterministic number](WILSON_GAUSSIAN_OVERLAP_RATE.md#1-a-deterministic-hilbert-space-number) $\lambda=\lambda(n,c)>0$,
$$
 \boxed{\begin{aligned}
    E_B(g)&\ge\lambda V_F(g)-o(1),\\
    \|K_Bg\|_2^2&\ge\lambda E_B(g)-o(1).
 \end{aligned}}                                                       \tag{1}
$$
The errors are uniform on **all** real $|g|\le1$, allowing any exterior dependence. Optimality means no larger fixed coefficient admits a uniform vanishing error. This is weaker than a lower bound on the exact gap at every lattice size. The upper restriction on the possible dissipation coefficient also holds for starting-site updates when $B\le w-1$, but the proof of the lower estimate below uses the touching convention.

## 2. An inequality retaining the low part of the gradient cost

Write $\mathfrak L_B=(m^2/b)L_F$ for the positive configuration diffusion generator in the outer cube in scaled units, and $S_t^B=e^{-t\mathfrak L_B}$. For invariant $u$ at the interior vertices with fixed sup bound set
$$
     Z_B(u)=\int_0^{(\log B)^2}
                    \langle D_F u,S_s^B D_F u\rangle\,ds .
$$
We claim, uniformly for that sup bound, that
$$
   V_F(u)^2\le E_B(u)
        \left(V_F(u)+C_{n,c} Z_B(u)\right)+O(B^{-\infty}).           \tag{2}
$$
Here and in the proof one may enlarge the finite constant at fixed $n,c$ to cover all sufficiently large $B$ on the sequence.

To see this, follow [the time integral proof](WILSON_CONDITIONAL_BLOCK_COMPARISON.md#3-a-time-integral-of-conditional-heat) with $H=L_F$ in unscaled units, $T=(m^2/b)(\log B)^2$ and $a_s=\int_s^T e^{-t H}u\,dt$ for $0<s<T$. Keep the actual integrated energy instead of bounding it by a multiple of $V_F(u)$. Since $0\le e^{-s x}-e^{-T x}\le1$ for $x\ge0$,
$$
  \|\nabla_F a_s\|_2^2
        =\langle a_s,H a_s\rangle
        \le \int_0^T\langle D_F u,e^{-tH}D_F u\rangle\,dt
        =\frac{m^2}{b} Z_B(u).
$$
Also $\|H a_s\|_2^2\le V_F(u)$. By the [splitting estimate (2)](WILSON_RELATIVE_BLOCK_IDENTITY.md#2-the-cost-at-weak-coupling), $H a_s$ is the sum of block residuals with squared cost at most
$$
       V_F(u)+(2\pi^2+o(1))\frac{m^2}{d_*^2} Z_B(u)+O(B^{-\infty}),
                \qquad d_*=\min(w-L+1,L).
$$
The uniform polynomial gradient estimate for $a_s$ and the partition are as in the time integral proof. Pair with $u$, use Cauchy on the blocks and let $s\downarrow0$ at fixed lattice. The pairing becomes $V_F(u)+O(B^{-\infty})$ by [the large-time bound](WILSON_CONDITIONAL_WILSON_MIXING.md#2-spectral-mass). Squaring gives (2).

## 3. The part missed by every finite mode list

First take an arbitrary sequence of invariant bounded readings and write $u_B=D_F g_B$. Use the subsequence and $Q,v,v_{j,B},w_{j,B}$ of [the coefficient proof](WILSON_EXTERIOR_COEFFICIENT_LIMITS.md#1-taking-a-subsequence-of-the-coefficients). The readings $w_{j,B}$ are invariant and uniformly bounded for each fixed $j$, since the coefficients depend only on the exterior. We claim
$$
        \lim_{j\to\infty}\lim_{B\to\infty} Z_B(w_{j,B})=0 .
$$
For each $s>0$ the iterated limit of the integrand is zero by [the heat pairing (4)](WILSON_EXTERIOR_COEFFICIENT_LIMITS.md#3-the-heat-pairing-sees-only-the-coefficient-trace) and $P_F w_{j,B}\to0$ for fixed $j$. The inner limit there exists by expansion using (2) and (4) of that note. To justify integration to the moving endpoint, [the heat estimate (1)](WILSON_CONDITIONAL_WILSON_MIXING.md#1-exponential-estimate-with-a-uniform-floor) applied at $s/2$ in scaled units bounds the integrand by
$$
               e^{-a s} V_F(w_{j,B})+O_j(B^{-\infty})
$$
for fixed $a>0$. For fixed $j$ the error integrates to zero in the limit, and the limiting value of the variance is at most $v$, independent of $j$. Dominated convergence on a fixed interval followed by this tail estimate proves the claim.

Set $r=v-\operatorname{Tr}Q\ge0$. From (1) of the coefficient proof we have $\lim_j\lim_B V_F(w_{j,B})=r$. Therefore (2) yields
$$
        \liminf_{j\to\infty}\liminf_{B\to\infty} E_B(w_{j,B})\ge r.   \tag{3}
$$
For $r>0$ one can divide by the bracket after taking $B\to\infty$ for all sufficiently large $j$, then take $j\to\infty$. For $r=0$ positivity suffices. In particular all residual squared norm missed by the finite-mode expansion costs at least its full value in the limiting energy. No sup bound uniform in $j$ was used.

## 4. The finite-mode contribution

Use [the coefficient pairing (2)–(3)](WILSON_EXTERIOR_COEFFICIENT_LIMITS.md#2-a-rule-for-operators-respecting-the-exterior) with $A_B=K_B$ and $A=\mathcal K$ the limiting Gaussian update operator. Its hypotheses hold by [the convergence of each update](WILSON_BLOCK_HEAT_CHAOS.md#1-one-update-on-a-dense-set), the fixed number of projections and the unaltered exterior. Thus in the expansion of $E_B(u_B)$ the mixed term has iterated limit zero and the energy of $v_{j,B}$ has iterated limit $\operatorname{Tr}(Q\mathcal K)$. Together with (3) and [the Gaussian rate](WILSON_GAUSSIAN_OVERLAP_RATE.md#2-products-cannot-lower-the-gaussian-rate) this gives
$$
   \liminf_{B\to\infty} E_B(u_B)\ge
            \operatorname{Tr}(Q\mathcal K)+v-\operatorname{Tr}Q
            \ge\lambda\operatorname{Tr}Q+v-\operatorname{Tr}Q
            \ge\lambda v .
$$
Indeed $Q$ is positive, annihilates constants, and $\lambda\le1$. The left side does not depend on $j$. It equals the lower limit of $E_B(g_B)$ since all updates retain the exterior of $F$. Starting with a sequence violating the uniform first inequality of (1) would contradict this on the extracted subsequence.

For general $g$ use [the vertex Haar decomposition](WILSON_CONDITIONAL_BLOCK_COMPARISON.md#4-removing-gauge-restrictions). The invariant part is still bounded by one. The other part has energy at least its full squared norm and the two parts are orthogonal for both forms. Again $\lambda\le1$. This proves the first inequality without symmetry assumptions. For the second, $P_F K_B=0$ gives $E_B(g)^2\le V_F(g)\|K_Bg\|^2$. The first inequality implies the second with a vanishing additive error by $x^2/(x+\epsilon)\ge x-\epsilon$ for $x\ge0$, using a positive error.

## 5. Optimality

Suppose the dissipation bound holds with coefficient $\gamma$ and uniform vanishing error. Test any fixed real trigonometric polynomial of finitely many smooth outer readings, rescaling by a fixed bound. By [the convergence under repeated updates](WILSON_BLOCK_HEAT_CHAOS.md#2-products-and-heat), the full Gaussian space satisfies the corresponding dissipation inequality, first on a dense span and then on all of it by boundedness. Hence $\gamma\le\lambda$ by the Gaussian rate proof. This upper argument works also for starting-site updates between the two conventions there. A variance improvement in the touching convention would imply a dissipation improvement and is excluded as well.

The theorem identifies a weak coefficient on polynomial **bare** windows. The fixed physical window hypothesis of [the mass criterion](WILSON_LOCAL_CUBE_CRITERION.md) is outside its size range. In particular the comparison neither proves a physical gap nor rules one out.

