# A lower bound from almost parallel sections in a small random rotation field

27 December 2026 · Proof for review · [Independent observations](WILSON_ISOTROPIC_ROTATION_NOISE.md) · [Interior Wilson law](WILSON_INTERIOR_GAUSSIAN_MODES.md)

## 1. A finite graph limit allowing moving backgrounds

Fix a connected finite graph with $n$ vertices and $m$ edges, oriented once each. An $SU(2)$ field $W$ gives the map on adjoint three-vectors
$$
        (D_W f)_e=f_{x}-\operatorname{Ad}_{W_e} f_y,\qquad e=xy.
$$
Let $\lambda(W)$ be the least eigenvalue of $D_W^*D_W$. Suppose $b\to\infty$, $W_b\to W$ are deterministic and
$$
       U_{b,e}=\exp(\xi_{b,e}/\sqrt b)\, W_{b,e},\qquad
                               \xi_b\ \Longrightarrow\ \xi
$$
jointly on all edges, using imaginary quaternions. The variables $\xi_b$ need not be independent. Linearized coordinates are Euclidean on imaginary quaternions. Write $\mathcal H=\ker D_W$, $h=\dim\mathcal H$. Its dimension is at most three because value at a vertex determines a parallel section on a connected graph. Each unit section in $\mathcal H$ has norm $n^{-1/2}$ at every vertex.

If $h=0$, $b\lambda(U_b)\to\infty$ in probability. Otherwise, after taking a subsequence, there is a deterministic subspace
$$
       T\subset\ker D_W^*,\qquad
             \operatorname{codim}_{\ker D_W^*}T\le h
$$
such that for every real $u$,
$$
 \boxed{\displaystyle
     \limsup_b\Pr\{b\lambda(U_b)\le u\}
       \le
       \Pr\left\{
         \min_{\substack{f\in\mathcal H\\\|f\|=1}}
                4\left\|\operatorname{proj}_T
                           (\xi_e\times f_x)_{e=xy}\right\|^2\le u\right\}.} \tag{1}
$$
The statement holds after such extraction on **any** starting subsequence. In particular one can start with a sequence approaching the limsup of interest. The backgrounds need no bound on the speed at which they approach $W$.

Take $P_b$ the orthogonal projection onto $\ker D_{W_b}^*$, and extract a convergent subsequence, $P_b\to P$. Then $P$ is a projection, $P D_W=0$, and its rank is at least $3(m-n)$. This gives the asserted properties for $T=\operatorname{ran}P$. For a deterministic converging vector list $\xi_b\to\xi$,
$$
    \sqrt b(D_{U_b}-D_{W_b})f
       \ \longrightarrow\
        (-2\xi_e\times\operatorname{Ad}_{W_e} f_y)_e
$$
in operator norm by the quaternion commutator. If $b\lambda(U_b)\le u$ infinitely often, take unit minimizing sections and pass to a further subsequence with limit $f$. Then $f\in\mathcal H$. Projecting the difference before taking the limit discards **all** of $D_{W_b}$ and gives $4\|P(\xi_e\times f_x)_e\|^2\le u$. This also handles the zero-kernel case by contradiction.

To see the probability assertion directly, the limiting event is closed by compactness of the unit sphere in $\mathcal H$. On any fixed closed ball of possible $\xi_b$, the prelimit events must eventually be contained in any fixed closed positive-radius neighborhood of the limiting event, by the deterministic subsequence argument. Use weak convergence on closed sets, tightness and then shrinking neighborhoods. For an empty limiting event use eventual exclusion on each ball. This proves (1).

## 2. A flat background and a Gaussian comparison

Let $D$ be the ordinary scalar incidence and $\Pi$ the orthogonal projection in edge space onto $\ker D^*$. If $W=1$, $\ker D_W^*$ consists of three copies of that space. Write $f_x=v/\sqrt n$ with $|v|=1$. For a centered Gaussian $\xi$ with covariance $\Sigma\otimes I_3$, put $C=\Pi\Sigma\Pi$. If $T$ is the whole cycle space with colors, the variable on the right of (1) is
$$
             \frac4n\min_{|v|=1}
                        \sum_{j=1}^{m} c_j |g_j\times v|^2,            \tag{2}
$$
where $c_j$ are the eigenvalues of $C$ and the $g_j$ are independent standard three-vectors. This follows by diagonalizing the edge covariance after projection. The same formula holds for a deterministic lower covariance $C$ in the following sense: for each fixed $v$ the squared norm is stochastically larger, by eigenvalue monotonicity. A conclusion about the minimum requires a joint argument, given below.

If $W_b=W=1$, there is equality in law in the limit with the full cycle projection. For a deterministic converging fluctuation list use the preceding lower bound with $P_b=P=\Pi\otimes I_3$. For the upper bound, for any unit parallel $f$, take $f+b^{-1/2}w$ and normalize. Choose $D_1 w$ to cancel the component of $(-2\xi_e\times f_x)_e$ in $\operatorname{ran}D_1$. The limit of the scaled Rayleigh quotient is the remaining squared norm. Minimize over $f$. The deterministic convergence is uniform on compact fluctuation sets by subsequence extraction and continuity of the limiting minimum, giving convergence in law.

Here is a useful uniform version. In $\ker D_1^*$ allow a subspace $T$ of codimension at most three, and suppose the limiting Gaussian has projected covariance at least $C\otimes I_3$, $0\preceq C=\Pi C\Pi\preceq K I$. For each $v$ use the edgewise cross product with $v$ followed by projection on $T$. The covariance of this list dominates the compression to $T$ of $C\otimes (I-vv^{\mathsf T})$. This lower covariance, of norm at most $K$, has trace at least $2\operatorname{Tr} C-3K$. A joint lower estimate on the **minimum** is available when the projected upper covariance is also bounded, or when a bounded component can be isolated.

In detail, write the projected Gaussian as $\zeta+\zeta'$ with $\zeta$ of covariance $C\otimes I_3$ and an independent remainder of the complementary covariance. Condition on $\zeta'$ and take $T'$ inside $T$ perpendicular to the three lists $\zeta'\times e_i$ for the coordinate colors $e_i$. This loses at most three further dimensions and kills the remainder for every $v$. The lower bound is therefore given by the minimum for $\zeta$ with the **same** $T'$ for all $v$, of codimension at most six in $\ker D_1^*$. In particular, if $K$ is fixed, $\operatorname{Tr} C\le C_* n$ and $n$ is large, for each fixed $\epsilon>0$,
$$
 \Pr\left\{\min_{|v|=1}\frac4n
     \|\operatorname{proj}_T(\xi\times v)\|^2
                  \le 8\operatorname{Tr} C/n-\epsilon\right\}
                                     \le C_{\epsilon,K,C_*}/n.        \tag{3}
$$
Indeed, first for fixed unit $v$ the quadratic in $\zeta$ before multiplication by $4/n$ has mean in $[2\operatorname{Tr} C-6K,2\operatorname{Tr} C]$ and variance at most $4K\operatorname{Tr} C$, by summing independent squared normals after diagonalization. Test the three coordinate units and their three normalized two-coordinate sums. Chebyshev and polarization bound all entries of the resulting symmetric three by three form within $\epsilon/4$ in operator norm after division by $n$, except with probability at most $C_{\epsilon,K,C_*}/n$ (take the six tolerances strictly below $\epsilon/100$). This proves (3), conditionally and then unconditionally. For this argument projection onto the full cycle space commutes with a common cross product, so the discarded gradient covariance never enters.
