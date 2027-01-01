# Removing the cost of changes of gauge frame and link length

31 December 2026 (New York) · Proof for review · [Two moving cuts](WILSON_RADIAL_OBSERVATION.md) · [Low strengths](WILSON_RADIAL_PROFILES.md) · [Finite checks](scripts/check_wilson_radial_frame.py) · [Record](data/wilson_radial_frame.json)

## 1. A wider interval at high strength

Use the [ordinary periodic Wilson cube and definitions of §§1–2](WILSON_RADIAL_OBSERVATION.md#1-what-can-be-proved-on-the-original-measure), with $S=L^3$, $k=RD$, $b\asymp\log D$ at fixed $P$, and unit bounded gauge-invariant real readings. For any fixed
$$
        0<c<1/\sqrt3,\qquad
        \delta=c\sqrt{(\log k)/S},\qquad s_+=b(1-\delta),
$$
we obtain
$$
      \boxed{\displaystyle
      \frac1k\sum_{i\in I_j}(v_i-V_i(s_+))\le k^{-(1-\sqrt3 c)^2+o(1)}.}                   \tag{1}
$$
This holds uniformly over the readings, including those of the starting pair of a block. It improves the constant $1/\sqrt6$ in the direct change of noise variance. The two-step observation has $24S$ real Gaussian coordinates. To leading order only $12S$ of them need be charged in a change of noise. We use the simultaneous face estimate, the Gaussian factorization at $b$, and local gauge invariance.

For reflection-odd readings one may therefore use the interior interval
$$
    s_-=o(b/L),\qquad s_+=b(1-c\sqrt{(\log k)/S})
$$
in the variance estimate of the moving-cut argument, replacing the displayed error there by $o(1)$. This combines (1) with [the odd low-strength estimate](WILSON_RADIAL_PROFILES.md#1-statement). It applies also to its §§7–8, since the extra weak-channel test $f|f|$ is odd. Both omitted intervals still shrink. No lower bound on the surviving affinity has been obtained.

## 2. A predictor that uses only the data

Write $m=\sqrt b\,Z_i$, $t=\sqrt b$, $\epsilon=(1-\delta)^{-1/2}-1$. The rescaled observation at $s_+$ has law $y=m+(1+\epsilon)G$ given the field. Here $G$ is standard Gaussian independent of the Wilson field. In each quaternion slot $e$,
$$
 |m_e|\le 2t,\qquad
 \mathbb E(2t-|m_e|)^2
   \le b\,\mathbb E(1-W_e)^2\le C/b .                             \tag{2}
$$
Indeed $|Z_{i,e}|^2=2+2W_e$ with $W_e$ the corresponding temporal half-trace and $2-|Z_{i,e}|\le 1-W_e$. Use [the finite face bound](WILSON_FACE_LAPLACE_ORDER.md#1-bound).

Take the full-strength conditional mean $g_i(h)=\mathbb E[F\mid m+G=h]$ using its everywhere defined Gaussian density formula. It is invariant under independent vertex gauges on each of the two first slices. In fact these gauges transform $m$ in the same way as the output and preserve $F$ and the prior. By the splitting at $b$ and averaging, its loss in predicting $f_i$ has mean at most $1/k$ averaged over $i$ in a block.

At $s_+$ use $g_i$ after applying to $y$ the slotwise map
$$
       R_\epsilon(y)=y-\epsilon A_t(y),\qquad
       A_t(x)=\frac{|x|^2-4t^2}{|x|^2+4t^2}\,x .                   \tag{3}
$$
This calculation needs only the observed arrays and parameters. At a point of norm $2t$, $A_t$ is zero and its derivative is orthogonal projection onto the radial line. Also $A_t(x)=t A_1(x/t)$, with bounded first and second derivatives of $A_1$. We will additionally change the **representative** of the output by a gauge transformation depending on the field and $G$. This is only a change of variables in the proof. It leaves $g_i$ exactly unchanged.

## 3. Choosing representatives independently in finite blocks

Fix a large integer $r$. On each of the two slices partition each coordinate cycle into intervals of $r$ through $2r$ vertices. Pin the gauges at both ends of each interval in every coordinate, that is, pin the boundary of every box. Use one block for all edges internal to each box. Use single-edge blocks for crossing edges, which have two pinned endpoints. There are $2S-O(S/r)$ free vertices. Each block has bounded size for fixed $r$. The following work is conditional on the entire Wilson field and on $i$, so the Gaussian inputs are independent across blocks.

In a block with $a$ edge slots and $q$ free vertices let $N$ be the Euclidean norm of the vector of deficits $2t-|m_e|$. In a good block, meaning all $|m_e|\ge t$, take the real linear map on imaginary quaternions at free vertices
$$
       (L_m u)_e=u_x m_e-m_e u_y,\qquad e=xy ,
$$
using zero at pinned vertices. This is the derivative of the vertex action. Its image is perpendicular to the $a$ slotwise radial directions. Along any edge,
$t\,\big||u_x|-|u_y|\big|\le |(L_m u)_e|$. Using paths to the boundary gives $\|u\|\le C_r\|L_m u\|/t$. Thus $K=(L_m^*L_m)^{-1}L_m^*$ has norm at most $C_r/t$ and $P_g=L_m K$ is a rank-$3q$ orthogonal projection. Set $K=0$ in a bad block and for $q=0$.

Let $\chi$ be a smooth function equal to 1 on $[0,1]$ and zero on $[2,\infty)$. Put $u=\chi(|G|/t)KG$, now with $G$ restricted to this block. Let $U$ act on edge arrays by the vertex gauges $\exp(-\epsilon u_x)$. Define
$$
       T(G)=U R_\epsilon(m+(1+\epsilon)G)-m,\qquad
       W(G)=\frac{T(G)-G}{\epsilon},\quad J=DW .                    \tag{4}
$$
The union of these actions is one gauge transformation, since all crossing edges have pinned endpoints. The exact output of the predictor in §2 is $g_i(m+T(G))$.

## 4. How many directions remain

For $0<\epsilon\le1/2$ the following bounds hold everywhere, with constants depending on the fixed block size.
$$
    |W|\le C_r(N+|G|),\qquad \|J\|\le C_r.                         \tag{5}
$$
Indeed $|A_t(m)|\le C N$ by (3) and the derivative bound. Write $y=m+(1+\epsilon)G$, so
$$
          W=G-A_t(y)+\frac{U-I}{\epsilon} R_\epsilon(y).
$$
The last term is supported on $|G|\le 2t$, where $|R_\epsilon(y)|\le C_r t$, $\|U-I\|\le C_r\epsilon |G|/t$ and $\|D_G U\|\le C_r\epsilon/t$. This proves both assertions by differentiation. Consequently for sufficiently small $\epsilon$ at fixed $r$, $T$ is a smooth global diffeomorphism. The inverse equation is a strict contraction and $I+\epsilon J$ has positive determinant.

In a good block let $P_a$ project slotwise onto the lines through $m_e$, and $P_*=I-P_a-P_g$. We claim
$$
 \begin{aligned}
  \|W-P_*G\|_{L^2(\gamma)}+\|J-P_*\|_{L^2(\gamma;\mathrm{HS})}
      &\le C_r(N+t^{-1}+\epsilon),\\
  \mathbb E_\gamma\big[|W|^2+\operatorname{Tr}(J^2)\big]
      &\le 2(3a-3q)+C_r(N+N^2+t^{-1}+\epsilon) .                \tag{6}
 \end{aligned}
$$
Here $\gamma$ is the block standard Gaussian law. To check the first line on $|G|\le t$, expand $A_t$ at the array with entries $2t m_e/|m_e|$. Its derivative there is $P_a$ and $\|D^2 A_t\|\le C/t$. Thus the error of replacing $A_t(y)$ by $P_a G$ in value and first derivative is bounded by
$C_r[N+\epsilon(1+|G|)+(N+|G|+1)^2/t]$.

On this ball $u=K G$. For $\mathcal L_u x=(u_v x_e-x_e u_{v'})_{e=vv'}$ we have $U=\exp(-\epsilon\mathcal L_u)$. Hence
$$
    \frac{U-I}{\epsilon}m=-P_g G+O_r(\epsilon |G|^2/t),
$$
and the remainder derivative is $O_r(\epsilon |G|/t)$, by the exponential series. Replacing $m$ on the left by $R_\epsilon(y)$ costs at most $C_r(1+|G|)(|G|+1+\epsilon N)/t$ in value and derivative using (5) and the bounds preceding (6). Use $N\le C_r t$, the Gaussian moments and the exponentially small Gaussian tail beyond $t$ with (5). This proves the first line of (6). The second follows by Cauchy–Schwarz and $\operatorname{Tr}(P_*^2)=\mathbb E|P_*G|^2=3a-3q$. For a bad block we can still use the second line after increasing $C_r$, since $N\ge t\ge1$ and (5) holds.

Let $\mathcal E_i$ be the field event that fewer than $\lceil S b^{-4/3}\rceil$ of the $6S$ slots have $X_e=b(1-W_e)>b^{1/3}$. With $l=\lceil S b^{-4/3}\rceil$ we have
$$
   \Pr(\mathcal E_i^c)
      \le {6S\choose l} 2^{3l/2}e^{-l b^{1/3}/2}
      \le e^{-\Omega(S/b)} .                                      \tag{7}
$$
All slots represent distinct faces containing the time direction. Apply the [simultaneous face bound](WILSON_FACE_LAPLACE_ORDER.md#1-bound) at coefficient $1/2$ to each subset. The binomial log cost is $O(l\log b)$. On $\mathcal E_i$, summing $N^2$ over blocks gives $O(S b^{-1/3})$ by $2t-|m_e|\le X_e/t$ on unflagged slots and $2t-|m_e|\le2t$ on the others. Cauchy–Schwarz also gives $\sum N=o(S)$. Thus
$$
 \sum_{\rm blocks}\mathbb E_\gamma[|W|^2+\operatorname{Tr}(J^2)]
      \le 2(12+C/r+o_r(1))S.                                      \tag{8}
$$
Indeed $\sum a=6S$ and $\sum q=2S-O(S/r)$. The little-oh is for fixed $r$ and is uniform on $\mathcal E_i$.

## 5. Likelihood moments and the risk

Keep conditioning on the field and $i$. Write $D_T=d(T_\#\gamma)/d\gamma$ on one block. The Jacobian formula gives
$$
 \begin{aligned}
 \ell&=\log D_T(T(G))
     =\tfrac12(|T(G)|^2-|G|^2)-\log\det(I+\epsilon J)\\
    &=\epsilon A+\tfrac12\epsilon^2 B+O_r(\epsilon^3),\\
 A&=G\cdot W-\operatorname{Tr}J,\qquad
 B=|W|^2+\operatorname{Tr}(J^2).
 \end{aligned}                                                     \tag{9}
$$
The remainder is uniform by (5). Gaussian integration by parts gives $\mathbb E A=0$ and $\mathbb E A^2=\mathbb E B$. In detail, for each smooth test $H$ with polynomial growth and derivatives, $\mathbb E[AH]=\mathbb E[W\cdot\nabla H]$. Put $H=A$, differentiate and integrate each $G_j$ by parts again. The terms containing second derivatives of $W$ cancel, leaving $\mathbb E\sum_{j,k}\partial_j W_k\partial_k W_j$ in addition to $\mathbb E|W|^2$. The maps in (4) have the required growth at fixed parameters. These identities are exact for the $\epsilon$-dependent $W$.

For fixed $p>1$,
$$
   \log\mathbb E_\gamma D_T^p
      =\log\mathbb E_\gamma e^{(p-1)\ell}
      \le \tfrac12 p(p-1)\epsilon^2\,\mathbb E B
                  +O_{p,r}(\epsilon^3(1+b)^3).                     \tag{10}
$$
Indeed (5) bounds $|A|+|B|$ by $C_r(1+|G|^2+b)$. Expand the exponential through degree two, bound the absolute remainder by a cubic times $e^{(p-1)|\ell|}$ and use $\epsilon b=o(1)$ and Gaussian integrability. Then use $\log x\le x-1$. The sign of $\operatorname{Tr}(J^2)$ by itself is immaterial.

Multiply the block moments for the joint likelihood $D$. The errors sum to $o(1)$ because $S\epsilon^3(1+b)^3=o(1)$. By (8) and $\epsilon\sim\delta/2$, on $\mathcal E_i$,
$$
     p^{-1}\log\mathbb E D^p
       \le (p-1)(3+O(1/r)+o_r(1)) c^2\log k .
$$
Choose $i$ uniformly in the block $I_j$. Transfer the old bounded squared loss under this joint law on the good fields by Hölder. Bound the cost of the bad fields by four times (7). Since $Y_i$ screens $F$ from the observation, the optimal new risk for predicting $f_i$ is $v_i-V_i(s_+)$. It is at most the risk of (3). We conclude
$$
 \frac1k\sum_{i\in I_j}(v_i-V_i(s_+))
 \le 4e^{-\Omega(S/b)}
    +4^{1/p} k^{-(1-1/p)+(p-1)(3+O(1/r)+o_r(1))c^2}.
$$
Set $p=1/(\sqrt3 c)$. For any exponent below $(1-\sqrt3 c)^2$, choose $r$ large enough, then take $D$ sufficiently large. This proves (1). Only the proof of the bound uses $r$. The predictor in (3) has no block parameter.

## 6. Scope

The [finite checks](scripts/check_wilson_radial_frame.py) test the quaternion projection, the change of variables and its Jacobian on small arrays, as well as the second-order Gaussian identity for polynomial vector fields by deterministic quadrature. Run from the project directory

~~~sh
python3 -B -W error scripts/check_wilson_radial_frame.py | diff -u data/wilson_radial_frame.json -
~~~

These are finite diagnostics. The analytic proof above has not been formalized in Lean.
