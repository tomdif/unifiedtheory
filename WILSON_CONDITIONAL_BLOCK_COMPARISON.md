# Conditional variance by overlapping updates on the Wilson box

28 December 2026 (New York) · Proof for review · [Splitting identity](WILSON_RELATIVE_BLOCK_IDENTITY.md) · [Upper test](WILSON_BARE_OVERLAP_TEST.md)

## 1. Geometry and conclusion

In the four-dimensional $SU(2)$ Wilson law use $B=\sqrt b\to\infty$. Fix $n\ge2$. Take integers $L<w\le2L$, $m=(n-1)L+w$, with
$$
         B\le w,\quad m\le B^{1+1/2000},\quad
         \min\text{ period}>400m,\quad w/L\longrightarrow c\in(1,2] .
$$
All lengths here count lattice spacings. With $i\in\{0,\ldots,n-1\}^4$ set
$$
   I_i=iL+\{1,\ldots,w\}^4,\quad I=\bigcup_i I_i=\{1,\ldots,m\}^4,\quad
   F_i=F(I_i),\quad F=F(I)
$$
where $F(J)$ denotes all links touching $J$. Use
$$
      P_U=\mathbb E[\,\cdot\,\mid U^c],\quad D_U=1-P_U,\quad
            V_U(g)=\|D_U g\|_2^2,\qquad d_*=\min(L,w-L+1).
$$
For every measurable real $|g|\le1$, with arbitrary exterior dependence, the true expectation over all links satisfies
$$
  \boxed{\displaystyle
      V_F(g)\le C_B \sum_i V_{F_i}(g)+O(B^{-\infty}),
       \qquad C_B=1+\left(\frac23+O(B^{-1/1000})\right)
                                           \frac{m^2}{d_*^2}.}       \tag{1}
$$
The constants are uniform in the reading and the allowed ambient volumes. The notation $O(B^{-\infty})$ means a bound by $C_a B^{-a}$ for each fixed $a>0$. The use of a bounded reading is essential to the error convention.

## 2. A partition for the link sets

First work on the line $1,\ldots,m$. At the interface of sites assigned to intervals $j$ and $j+1$, $j=0,\ldots,n-2$, let
$$
            t_0=(j+1)L,\qquad \theta=\frac{\pi(t-t_0)}{2d_*}
                                  \quad(t_0\le t\le t_0+d_*).
$$
Give the two labels weights $\cos^2\theta,\sin^2\theta$, all others zero. Between these segments continue the unique weight one, starting with label zero, ending with $n-1$. The segments can meet at endpoints. At integer $t$, positive weight at $j$ requires $jL+1\le t\le jL+w$ by the choice of $d_*$. In four dimensions take products in the four coordinates, assigning to each link the weights at its initial vertex clamped coordinatewise into $I$. For an incoming link from outside, this vertex after clamping is its other endpoint. Positive weight at $i$ thus requires membership in $F_i$.

Adjoin the square root of one minus the sum of squared weights as in [the splitting identity](WILSON_RELATIVE_BLOCK_IDENTITY.md). On a single transition, with the other coordinates fixed, the squared norm of the regular weights is $a q$, where $0\le a\le1$ and $q=\cos^4\theta+\sin^4\theta=1-\tfrac12\sin^2(2\theta)$. Their derivative in $\theta$ has squared norm $2a\sin^2(2\theta)$. The extra coordinate has squared derivative
$$
       \frac{a^2\sin^2(2\theta)\cos^2(2\theta)}{1-aq}
                                  \le 2a\cos^2(2\theta).
$$
Use the continuous one-sided limits at vanishing denominator. Thus the completed vector is Lipschitz in each site coordinate with constant $\pi/(\sqrt2\,d_*)$. Clamping preserves the estimates on neighbors and gives $O(1/d_*)$ across any two links on one face or at one site. These are exactly the requirements of [the splitting estimate (2)](WILSON_RELATIVE_BLOCK_IDENTITY.md#2-the-cost-at-weak-coupling).

## 3. A time integral of conditional heat

First assume $g$ invariant at the vertices of $I$. Write $H$ for the positive configuration generator on $F$, $S_t=e^{-tH}$, and set
$$
       T=(m^2/b)(\log B)^2,\qquad u_s=\int_s^T S_tg\,dt,\quad 0<s<T .
$$
Then $|u_s|\le T$, $u_s$ is smooth in the free variables and $Hu_s=S_sg-S_Tg$. Its gradient is polynomially bounded independently of $s$. Indeed the [short heat estimate](WILSON_CONDITIONAL_SPECTRAL_BAND.md#2-heat-gradients-with-no-input-moment-hypothesis) gives $|\nabla_F S_t g|\le C(\sqrt b+t^{-1/2})$, using the final interval of length $\min(t/2,1/(2b))$ in the same argument. This is integrable at zero. Also $P_F Hu_s=0$. Put $v=V_F(g)$. The spectral theorem gives $\|Hu_s\|_2\le\sqrt v$. By [the conditional variance theorem](WILSON_CONDITIONAL_WILSON_VARIANCE.md#1-result),
$$
 \begin{aligned}
     G_s&=\|\nabla_F u_s\|_2^2
          =\langle D_F u_s,Hu_s\rangle\le\sqrt{V_F(u_s)v},\\
     V_F(u_s)&\le Q G_s+O(B^{-\infty}),\qquad
               Q=(1+O(B^{-1/1000}))\,\frac{m^2}{3\pi^2 b}.
 \end{aligned}
$$
The power error absorbs the polynomial factor $T^2$. Hence $G_s\le Qv+O(B^{-\infty})$ by the quadratic inequality. Applying the splitting estimate to $u_s$ gives functions $h_{s,i}$ which have zero conditional mean on $F_i$, sum to $Hu_s$ and satisfy
$$
              \sum_i\|h_{s,i}\|_2^2\le C_B v+O(B^{-\infty}).
$$
Therefore
$$
       \langle g,Hu_s\rangle
           =\sum_i\langle D_{F_i} g,h_{s,i}\rangle
            \le\left(\sum_i V_{F_i}(g)\right)^{1/2}
                   (C_B v+O(B^{-\infty}))^{1/2}.
$$
Let $s\downarrow0$ at fixed lattice size. The left side becomes $v+O(B^{-\infty})$ by strong continuity and [the long heat estimate](WILSON_CONDITIONAL_WILSON_MIXING.md#2-spectral-mass) at $T$. Split the square root on the right and bound the main product by $(v+C_B\sum_i V_{F_i}(g))/2$. This proves (1) with no lower restriction on $v$.

## 4. Removing gauge restrictions

For $J\subset I$ write $A_J$ for the projection that averages over independent Haar gauge rotations at all vertices of $J$. Each $P_U$ commutes with each such projection, since each deterministic gauge preserves the Wilson law and the sigma algebra off $U$. Since a function off $F_i$ is invariant at $I_i$, $D_{F_i}\succeq 1-A_{I_i}$. Moreover
$$
                   \sum_i(1-A_{I_i})\succeq 1-A_I
$$
by commutativity and $\prod_i A_{I_i}=A_I$. Apply (1) to $A_Ig$, which is still bounded by one. For $(1-A_I)g$ its full squared norm is at most its sum of block variances by the projection comparison. Both sides split orthogonally, proving (1).

## 5. Consequences and a change of convention

For $K=\sum_i D_{F_i}$ we have $\langle g,Kg\rangle=\sum_i V_{F_i}(g)$ and $P_F K=0$. Cauchy and (1) imply
$$
          \|Kg\|_2^2\ge C_B^{-1}\langle g,Kg\rangle-O(B^{-\infty}).
$$
Indeed if $e=\langle g,Kg\rangle$, then $e^2\le(C_B e+\epsilon)\|Kg\|^2$ gives $\|Kg\|^2\ge e/C_B-\epsilon/C_B^2$.

For updates by **starting sites**, suppose also $B\le w-1$. Let $I_i^-=iL+\{2,\ldots,w\}^4$ and $I^-=\{2,\ldots,m\}^4$. Put $F_i^-=F(I_i^-)$, $F^-=F(I^-)$. For any deterministic $F_i^-\subset U_i\subset F_i$, including the links starting in $I_i$, monotonicity and (1) on the translated inner cube give
$$
      V_{F^-}(g)\le C_B^-\sum_i V_{U_i}(g)+O(B^{-\infty}),\qquad
      C_B^-=1+\left(\frac23+O(B^{-1/1000})\right)
                                    \frac{(m-1)^2}{(w-L)^2}.         \tag{2}
$$
The inner cover is valid for all sufficiently large $B$ since $c>1$. Here (2) controls the inner variance only. The dissipation conclusion for the touching convention used the full variance in (1). The distinction matters for the [necessary bound](WILSON_BARE_PROJECTION_OBSTRUCTION.md).

