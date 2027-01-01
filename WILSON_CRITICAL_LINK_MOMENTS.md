# Local moment identities at the critical ball response

28 December 2026 · Analytic proof for review · [Boundary law](WILSON_BALL_BOUNDARY_LAW.md) · [Wilson application](WILSON_CRITICAL_WILSON_FLATNESS.md)

## 1. Hypotheses and conclusion

Consider four-dimensional tori with all periods greater than $4R+8$, $R\to\infty$. Use the actual equilibrium inner product. The algebra needs orthogonal projections $Q_i$ indexed by positive links, with $Q_i,Q_j$ commuting unless the two distinct links lie on a common face. Take real readings $h$ and put
$$
 a_i=Q_i h,\quad E=\sum_i\|a_i\|^2>0,\quad H=\sum_i Q_i,\quad B=R^2 H,
 \qquad q=R^2\|Hh\|^2/E .
$$
Use the [zero-floor definitions](WILSON_BALL_BOUNDARY_LAW.md#1-a-signed-limit)
$$
 p=(1-|x|^2)_+,\quad A_z=R^2\sum_i p_{zi}Q_i,\quad
 Z_z=2A_z(1+A_z)^{-1},\quad D=\tfrac12\sum_z\langle h,Z_z h\rangle,\quad
 W=SR^2E,\quad S=\sum_xp(x/R).
$$
Here $p_{zi}$ is the endpoint average at center $z$. The critical hypotheses are
$$
                       q\to0,\qquad 2D/W\le1+o(1).                   \tag{1}
$$
Write $j\sim i$ for distinct cofacial links, $j\parallel_* i$ for just the six opposite links on those faces, and $d_{ij}=x_j-x_i$ for the shortest midpoint displacement in ticks (a vector here). Then
$$
\boxed{\begin{aligned}
 \sum_i\left\|a_i+\sum_{j\sim i} Q_i a_j\right\|^2
   +\sum_i\left\|a_i+\sum_{j\parallel_* i} Q_i a_j\right\|^2 &=o(E),\\
 \sum_i\left\|\sum_{j\sim i}d_{ij}\, Q_i a_j\right\|^2 &=o(E),\\
 \sum_{i\ne j,\ j\not\sim i}\min(|d_{ij}|^2,R^2)\|Q_j a_i\|^2 &=o(E).
\end{aligned}}                                                       \tag{2}
$$
The middle norm sums the squares in the four coordinates. In particular the first spatial moment vanishes in a relative squared norm, before averaging over any directions in color space. These are necessary conditions on a sequence satisfying (1).

## 2. Retaining the directional squares

Write $H_\mu$ for the sum in direction $\mu$. In the [overlap estimate](WILSON_PATCH_PROFILE_BOUND.md#2-summing-the-translated-forms) the nonnegative term added before matching is
$$
           \tau\sum_{z,\mu}\left\|\sum_{i:\mu_i=\mu}p_{zi}a_i\right\|^2,
                    \qquad R^2\tau\to I/(2M)=1,
$$
with $I=\int p$, $M=\int p^2=I/2$, before restoring the squared factor $R^4$. Under (1) the [spectral remainder](WILSON_BALL_BOUNDARY_LAW.md#2-recovering-the-mixed-form) gives $\sum_z\|A_z h\|^2/W\to1$. The upper estimate with the added term has the same limit. Hence the directional square sum without $\tau$ is $o(R^4 E)$. The [mixed estimate](WILSON_BALL_MIXED_DIFFERENCES.md#1-the-cost-discarded-in-the-overlap-inequality) already gives the last line of (2) except for consecutive collinear links.

For a common direction, separate links into layers by their starting coordinate on that axis. All pairs between distinct layers commute and have inner product $\|Q_j a_i\|^2\ge0$. The within-layer squares are nonnegative as well. In particular the contribution of consecutive collinear pairs is bounded by the directional square sum, and their coefficient $\sum_z p_{zi}p_{zj}$ is $(M+o(1))R^4$. This finishes the last line of (2). Now in the directional squares replace the translated overlaps by $MR^4$. For the diagonal and cofacial pairs the error is $o(R^4 E)$ by fixed range and Cauchy–Schwarz. On all remaining pairs the entire absolute cost is $o(R^4 E)$ by the last line of (2). It follows that
$$
                       \sum_\mu\|H_\mu h\|^2=o(E).                  \tag{3}
$$

## 3. Testing by another list of residuals

Let $b_i=Q_i b_i$ satisfy
$$
          \sum_i\|b_i\|^2+\sum_{i,k}\|Q_k b_i\|^2=O(E).             \tag{4}
$$
For arbitrary deterministic $|c_i|\le1$, $\|\sum_i c_i b_i\|^2=O(E)$. Indeed handle the diagonal and the 18 cofacial neighbors by Cauchy–Schwarz. For any other distinct pair use $\langle b_i,b_j\rangle=\langle Q_j b_i,Q_i b_j\rangle$ and sum the squares. The same argument using the last line of (2) gives
$$
   \sum_{i\ne j,\ j\not\sim i}\min(|d_{ij}|,R)|\langle b_i,a_j\rangle|
                                                            =o(E).   \tag{5}
$$
In particular the row sums in the first line of (2) pair to $o(E)$ against every such list. For the first sum pair $\sum b_i$ with $Hh$, and for the second pair direction by direction with $H_\mu h$ using (3). In each case remove the omitted pairs by (5).

For the first moment let $c$ be smooth and compactly supported strictly inside the unit ball, $c_{zi}=c((x_i-z)/R)$ and $b_z=\sum_i c_{zi} b_i$. Applying the preceding expansion and counting the $O(R^4)$ centers per link gives $\sum_z\|b_z\|^2=O(R^4 E)$. The spectral remainder gives $\sum_z\|(A_z-Z_z)h\|^2=o(W)$. Moreover
$$
 \sum_z\langle Z_z h,A_z Z_z h\rangle\le4W
$$
by spectral calculus. On the support of $c_{zi}$ the weights $p_{zi}$ have a fixed positive lower bound. Thus $\sum_{z,i:c_{zi}\ne0}\|Q_i Z_z h\|^2=O(R^4 E)$. Pairing first with the remainder and then with $Z_z h$ yields
$$
          \sum_z\langle b_z,A_z h\rangle=o(R^5 E)+O(R^4 E).
$$
In this sum subtract $R^2\langle\sum_{z,i}c_{zi}p_{zi} b_i,Hh\rangle$. This costs at most $O(R^6\sqrt E\|Hh\|)=o(R^5 E)$ by (1) and the deterministic coefficient estimate. After division by $R^5$,
$$
     \sum_{i,j} R^{-3}\sum_z c_{zi}(p_{zj}-p_{zi})\langle b_i,a_j\rangle
                                                                =o(E).
$$
The coefficient is bounded by a constant times $\min(|d_{ij}|,R)$ for distinct links by Lipschitz continuity. Hence only cofacial pairs remain by (5). For each such offset the coefficient tends uniformly to $d_{ij}\cdot\int c\nabla p$ by the interior quadratic formula, including the endpoint averages. The integrals span all four directions by taking $c(x)=x_k$ times a nonnegative nonzero radial bump. This proves the desired weak first-moment identities against (4).

Finally take $b_i$ to be each row itself, one component at a time. These lists satisfy (4). Indeed each entry is a bounded linear combination of $Q_i a_j$ at bounded offsets including $j=i$. For $k$ away from $i$ and its cofacial neighbors commute $Q_k$ through $Q_i$ and apply the last line of (2) together with the bounded number of exceptions at $j$. For $k$ near $i$ use contraction. This proves the strong statements (2). All estimates are independent of the volume and remain valid for common direct sums over readings.
