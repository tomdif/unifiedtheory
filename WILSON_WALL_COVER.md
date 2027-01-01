# Smoothing all active wall links by a covered sweep

27 December 2026 (New York) · Finite estimate for review · [Wall law](WILSON_CELL_WALL_REDUCTION.md) · [Gauge test](WILSON_WALL_GAUGE.md) · [Application](WILSON_WALL_LOOP_TEST.md)

## 1. Testing a violation using only words that refresh everything

Take $m$ conditional projections $P_i$ on a probability space, $D_i=1-P_i$, $J=\sum_i D_i$ and $T=1-J/m$. For $0<\gamma<1$ write
$$
   \mathcal B=\gamma J-J^2,\qquad d(f)=\langle f,\mathcal B f\rangle,
   \qquad q=1-1/m,\quad a=1-\gamma/m .
$$
Expand $T^k$ as an average of words of length $k$ in the projections. Put $C_k$ equal to the contribution of those words in which **every index appears**, keeping the original factor $m^{-k}$. It preserves the real unit ball in sup norm. The norm of the missing contribution on $L^2$ is at most $m q^k$ by contraction and the union bound on missing indices.

Suppose $|f|\le1$ and $d(f)\ge d_0>0$. For every sufficiently large **fixed** $k=k(m,\gamma,d_0)$ one has
$$
                 d(C_k f)\ \ge\ \frac{d_0^2}{16m^2}\,a^{2k}.      \tag{1}
$$
In particular the test functions after a covered sweep can have a very small deficit but the bound is independent of the lattice size.

To see this, let $A=\|\mathcal B_+^{1/2} f\|$, $B=\|\mathcal B_-^{1/2} f\|$, using positive and negative parts. They are at most $m$ since the spectrum of $J$ lies in $[0,m]$. Thus $A-B\ge d_0/(2m)$. Under $T^k$ the positive norm is at least $a^k A$, the negative one at most $a^k B$ by the spectral intervals of the two parts. Replacing $T^k f$ by $C_k f$ costs at most $m^2 q^k$ in each norm. Choose $k$ so that $2m^2(q/a)^k\le d_0/(4m)$. The new difference is at least $a^k d_0/(4m)$. Its square is a lower bound on the difference of squares. This proves (1) for every $\gamma<1$, even when $q>a^2$.

## 2. A Wilson bound independent of the raw reading's smoothness

Fix the outer boundary $z$ of [the wall complex](WILSON_CELL_WALL_REDUCTION.md). Let $u$ denote the remaining wall links. Write $\nu_z$ for their conditional law and $P_{i,z}$ for the corresponding update in this law. For two lists of links of the same geometry set
$$
                     D_1(v,v')=\sum_e |v_e-v_e'|
$$
using unit quaternions. If the held wall links in one update change by total distance $d$, the updated distribution changes by at most $12 b d$ in TV. Indeed the normalized log density before marginalizing the touched interior cells changes by at most $12 b d$. Each edge appears in at most six plaquettes of the four-dimensional Wilson price $b(1-a(U_p))$, and the scalar of a product changes by at most the sum of the individual chord changes. Normalization doubles the cost. Log ratio bounded by $c$ in both directions gives TV at most $1-e^{-c}\le c$. Taking marginals preserves the bound. The same estimate holds for $\nu_z,\nu_{z'}$ at $d=D_1(z,z')$ by applying the argument to the full interior of $C$. These are finite estimates with the given bare parameter $b$.

For any real function $\phi$ of the active wall links with $|\phi|\le1$, define
$$
                           f_z=C_{k,z}\phi .
$$
The same $\phi$ must be used for all boundary inputs being compared. For the output and each of its single-step predictions one has
$$
 \begin{aligned}
       |f_z(u)-f_{z'}(u')|&\le24bk\big(D_1(z,z')+D_1(u,u')\big),\\
       |P_{i,z}f_z(u)-P_{i,z'}f_{z'}(u')|
              &\le24b(k+1)\big(D_1(z,z')+D_1(u_{\rm held},u'_{\rm held})\big).
 \end{aligned}                                                      \tag{2}
$$
In a fixed word couple the two chains at each refresh by maximal coupling of the updated **wall** variables. Until a failure the only discrepancies are those in not-yet-refreshed entries of the original input and the unchanged boundary. At each step use the TV bound just proved. On success there is no dependence on the original active entries left in the final evaluation because every box appeared and the boxes cover all active entries. A failure costs at most two. For the second line apply first the extra refresh of $i$, which already ignores all entries resampled there. Average the resulting inequalities. This argument works for arbitrary bounded Borel $\phi$ and includes the constants from the retained word weights.

## 3. Change of the pinned deficit

Let $d_z(f_z)$ use the pinned generator and conditional probability $\nu_z$. One convenient bound is
$$
                 |d_z(f_z)-d_{z'}(f_{z'})|
                       \le 512 m^2 b(k+1) D_1(z,z').               \tag{3}
$$
Indeed $\|J_z f_z\|_\infty\le 2m$, while its pointwise change at identical active inputs is at most $48m b(k+1)D_1(z,z')$ by (2). For the integrand $\gamma f_z J_z f_z-(J_z f_z)^2$, the product rule for differences costs at most $(96m+192m^2)b(k+1)D_1(z,z')$. Changing the law costs at most $24(2m+4m^2)bD_1(z,z')$ by the preceding TV comparison. This proves (3).

Each covered word applied to a function invariant under the interior gauge group stays invariant there for every boundary, by equivariance of the Wilson conditional kernels. The use of a common $\phi$ in (2)–(3) will be arranged separately in each bin of boundary records.
