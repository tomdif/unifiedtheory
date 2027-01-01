# Matching a bare sequence to its dyadic weak scales

26 December 2026 · Proof for review · [Fixed-order limits](WILSON_ISOTROPIC_COEFFICIENTS.md) · [First decrement](WILSON_ISOTROPIC_LOOP.md) · [What precision is available](WILSON_RADIAL_EXTENSION.md)

## 1. A common scale parameter

Use the prescribed coefficients of the normalized radial Wilson construction. Let $P\ge2$ be fixed, $\kappa=11\log 2/(3\pi^2)$, and set
$$
 \begin{aligned}
 F_i(b)&=b+\sum_{l=0}^{P-1}\lambda_{i,l} b^{-l},\qquad
 F(b)=b-\kappa+\sum_{l=1}^{P-1}\lambda_{\infty,l} b^{-l},\\
 \alpha&=\lambda_{\infty,1},\qquad
 h_i=\sum_{j\ge i}(\lambda_{j,0}+\kappa),\qquad
 q(t)=t/\kappa+(\alpha/\kappa^2)\log t .                               \tag{1}
 \end{aligned}
$$
Only the scalar bounds of [the coefficient result (2)](WILSON_ISOTROPIC_COEFFICIENTS.md#1-result) are used here. In particular all coefficient differences and $h_i$ are bounded by $\epsilon_i=C_P(i+1)^{2P+2}4^{-i}$. The first two coefficients do not depend on the choice of higher orders in the triangular prescription. No numerical value of $\alpha$ is assumed.

Write $G=F^{-1}$ on the large branch. There is an increasing scale function $s_P$, normalized by
$$
 \boxed{\quad s_P(G(t))=s_P(t)+1,\qquad
              s_P(t)=q(t)+O_P(t^{-1}) .\quad}                         \tag{2}
$$
Put $s=s_P$ when the order is fixed. Suppose $n\to\infty$ and the bare sequence satisfies
$$
         q(B_n+h_0)-n\longrightarrow u,\qquad B_n\to\infty.             \tag{3}
$$
For **any real** $u$, at every fixed sufficiently large $k$ the forward trajectory $b_0=B_n$, $b_{i+1}=F_i(b_i)$ is defined in the weak region through $i=n-k$ for all sufficiently large $n$, and
$$
                b_{n-k}\longrightarrow t_k=s^{-1}(u+k).              \tag{4}
$$
All limits here concern the prescribed inverse couplings. The input may in particular be
$$
 B_n=\kappa n-\frac{\alpha}{\kappa}\log(\kappa n)
                        +\kappa u-h_0+o(1).                            \tag{5}
$$
At fixed $u$, $t_k=\kappa k+O_u(\log k)$ and $t_{k+1}=G(t_k)$. Thus a terminal family can be studied on lengths $2^k m$ with parameters comparable to $k$. The origin of $u$ uses the actual transient $h_0$. One can instead choose a common shift of $u$ and the length unit.

## 2. The autonomous function

For sufficiently large $t$ all maps are strictly increasing with derivative $1+O_P(t^{-2})$. The inverse satisfies
$$
 G(t)=t+\kappa-\alpha/t+O_P(t^{-2}),\qquad
 G'(t)=1+\alpha/t^2+O_P(t^{-3}).
$$
The coefficients come from finite polynomials in $1/t$, so the expansions can be differentiated. With $d(t)=q(G(t))-q(t)-1$, the terms of order $1/t$ cancel, $d=O_P(t^{-2})$ and $d'=O_P(t^{-3})$. The iterates have $G^l(t)\ge t+l\kappa/2$ and
$$
           |\log (G^l)'(t)|\le C_P\sum_{j\ge0}(t+j\kappa/2)^{-2}
                              \le C'_P/t.
$$
It follows that
$$
     s(t)=\lim_{l\to\infty}\{q(G^l(t))-l\}
         =q(t)+\sum_{j=0}^\infty d(G^j(t)),\qquad
     s'(t)=1/\kappa+\alpha/(\kappa^2 t)+O_P(t^{-2}).
$$
This proves (2), strict increase on a high half-line and uniqueness there by iterating (2) to infinity. In particular $(G^l)'(t)=s'(t)/s'(G^l(t))\to\kappa s'(t)$ uniformly on compact subintervals. For two truncations that agree below order $p\ge2$ their functions satisfy $|s_P(t)-s_{P'}(t)|\le C_{P,P'}t^{1-p}$. Indeed the one-step maps and inverses differ by $O(t^{-p})$. Telescope the inverse iterates using the uniform derivative bound and pass to their limits in $q$. Hence the limiting $t_k$ at these orders also differ by $O_{P,P',u}(k^{1-p})$. This is an estimate on the bookkeeping of the scale.

## 3. Pulling back an exact endpoint

Fix $T$ in a compact interval of the high half-line. Solve backwards $b_n=T$, $b_i=F_i^{-1}(b_{i+1})$, writing $b_i=b_i^{[n]}(T)$, $X_i=G^{n-i}(T)$ and $x_i=b_i+h_i$. In these coordinates
$$
 x_{i+1}=\widetilde F_i(x_i)=x_i-\kappa+
                   \sum_{1\le l<P}\lambda_{i,l}(x_i-h_i)^{-l}.
$$
For large $x$ this step decreases by between $\kappa/2$ and $2\kappa$ uniformly. Thus every inverse step exists on this branch for $T$ large, including at the first few indices where the ordinary $b_i$ need not decrease. Moreover
$$
 \widetilde F_i(x)-F(x)=\frac{\lambda_{i,1}-\alpha}{x}
                       +O_P(\epsilon_i/x^2),\qquad
 |(\widetilde F_i-F)'(x)|\le C_P\epsilon_i/x^2 .
$$
Apply the mean value theorem between $x_i$ and $X_i$ on the forward step, writing $J_i$ for the average derivative of $\widetilde F_i$ between them. Both arguments are comparable to $T+n-i$. Then
$$
   e_{i+1}=J_i e_i+\frac{\lambda_{i,1}-\alpha}{X_i}
                               +O_P(\epsilon_i/X_i^2),\qquad
      e_i=x_i-X_i,\quad e_n=h_n.                                     \tag{6}
$$
All partial products of $J_i^{\pm1}$ are bounded above and below by positive constants independent of $n$. Summing backwards gives
$$
       |e_i|\le C_P\left(|h_n|+\frac{\epsilon_i}{T+n-i}\right).        \tag{7}
$$
Indeed divide the sum at $j-i=(n-i)/2$, using the geometric tail in the second half. This proves convergence at every fixed distance from the endpoint and uniform bounded distance along the whole past.

An optional sharper scalar version is
$$
 b_0^{[n]}(T)
    =G^n(T)-h_0-\frac{\sum_{i\ge0}(\lambda_{i,1}-\alpha)}{G^n(T)}
                      +O_{P,T}((G^n(T))^{-2}).                       \tag{8}
$$
For $i\le n/2$, the inverse product through $i$ differs from one by at most $C(i+1)/X_0^2$, and $|1/X_i-1/X_0|\le Ci/X_0^2$. In the second half even the zeroth moment of the geometric tail is exponentially small. Applying these estimates in (6) proves (8). Also $\partial_T b_0^{[n]}(T)\to\kappa s'(T)$. To see this compare the two inverse derivative products. For each fixed distance from the endpoint the factor difference tends to zero by (7) and the coefficient bounds. The logs at distance $j$ have a common summable majorant $C_P/(T+j)^2$. Thus their log difference tends to zero. All these limits are uniform for $T$ in the indicated compact interval.

## 4. Forward sequences and a reduction to fixed tori

Take $k$ large and replace $n$ in the previous section by $n-k$. For $T=t_k$, (2) gives $s(G^{n-k}(T))=n+u$. By (7),
$$
           q\big(b_0^{[n-k]}(T)+h_0\big)-n\longrightarrow u.
$$
Since $q'$ is bounded below, (3) differs from this exact pullback in bare parameter by $o(1)$. The pullback for $T$ in a small fixed neighborhood has derivative bounded above and below independently of $n$. Hence the forward run is an exact pullback for $T_n=t_k+o(1)$ and (4) follows. Equation (5) follows in either direction by the mean value theorem in (3). Use one fixed high $k_0$ and compare pullbacks from $T_n,T$ there to obtain
$$
  \sup_{0\le i\le n-k_0}|b_i-t_{n-i}|=O(1),\quad
  |b_i-t_{n-i}|\le C\epsilon_i+o(1)                                  \tag{9}
$$
where the last $o(1)$ is uniform over those indices. In particular the integer widths in [the positive representation §4](WILSON_RADIAL_EXTENSION.md#4-fixed-choices-and-precision-of-a-stop) may be fixed once on this whole terminal sequence, using $t_{n-i}$ in their ceilings. This prevents discontinuous changes of the lists at fixed remaining depth.

Here is a useful Cauchy criterion. Write $\Lambda_l$ for finitely many fixed integer four-tori and $a_l$ for real numbers with $\sum_l a_l|\Lambda_l|=0$. Write $Z(\Lambda,b)$ for the **bare** Wilson partition function. Suppose at each fixed sufficiently large $k$ the following positive numbers converge to finite positive limits as $n\to\infty$:
$$
      Y_{n,k,l}=\int\sum_\Gamma
         \mathcal W_{n-k}^{\,2^n\Lambda_l}(U,\Gamma)\,dU .             \tag{10}
$$
The superscript specifies the starting torus. The integral is on the fixed torus $2^k\Lambda_l$. Use one high order and fixed $D$ with $D\kappa>\log16$. Then the balanced bare logarithms
$$
        \sum_l a_l\log Z(2^n\Lambda_l,B_n)                              \tag{11}
$$
are Cauchy. Indeed $2^k\min_l m(\Lambda_l)\gg C_* t_k$ for sufficiently large $k$ and this also holds earlier by (9). Choose $\sigma'<\kappa$ with $D\sigma'>\log16$. In (1) of the positive representation the actual compensated decrement is at least $\sigma'$ by raising the weak threshold. Thus for each fixed large $k$ the limsup error in replacing (11) by $\sum_l a_l\log Y_{n,k,l}$ is at most
$$
       C_D \sum_l |a_l|\,|\Lambda_l|\,16^k e^{-D t_k}
                           \longrightarrow 0 .                       \tag{12}
$$
The scalar factors cancel exactly. First take a limsup over pairs $n,n'$ at that $k$, then send $k$ to infinity. The argument works for every sequence satisfying (3), so a convergence assertion valid for interlaced sequences also yields independence of the $o(1)$ in (5). One can choose **any** large finite $P$ allowed by the regular estimates. If (10) is obtained in two such constructions for the same bare sequence, (11) has the same limit by ordinary uniqueness, without multiplying the difference of the two scalar prescriptions by the volume.

The choice $a(B)=2^{-q(B+h_0)}$ assigns $2^n a(B_n)\to2^{-u}$. This gives a length convention for the above test and does not identify any inverse particle mass. The criterion still needs the convergence in (10). A uniform bound for each $Y$ gives neither that convergence nor the long-time spectral behavior of the ratios.

