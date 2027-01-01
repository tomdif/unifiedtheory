# A Wilson transfer gap from weighted conditional projections and a seven-spin calculation

22 December 2026 · [Gemini Route B, Wave 13](mass_gap_swarm_20261221/route_b_affinity/verify_wave13.py) · [One-spin response recursion](WILSON_COLUMN_RETURNS.md#2-a-recursion-for-a-perturbed-spin) · [Arb replay](scripts/wilson_star_return_gap.py) · [Record](data/wilson_star_return_gap.json) · [Limit of this method](WILSON_STAR_OBSTRUCTION.md)

## 1. Result for review

Use the ordinary four-dimensional isotropic $SU(2)$ Wilson measure with probability Haar and plaquette weight $\exp(b\,\operatorname{Tr}(U_p)/2)$. The time transfer is normalized by its Perron eigenvalue. For every **even** periodic spatial rectangle with side lengths at least four the argument below gives the following lower bounds on the gap per lattice tick, including all electric sectors. Each row covers $0\le b\le B$.

| $B$ | Pair Poincaré gap at least | Covariance norm at most | Local ratio at most | Transfer gap at least |
|---:|---:|---:|---:|---:|
| 0.4415 | 0.272895 | 1.061621 | 0.870797 | 0.1383 |
| 0.4500 | 0.262656 | 1.107216 | 0.923922 | 0.0791 |
| 0.4530 | 0.259031 | 1.123721 | 0.943521 | 0.0581 |
| 0.4580 | 0.252977 | 1.152380 | 0.977513 | 0.0227 |
| 0.4600 | 0.250551 | 1.163418 | 0.991236 | 0.0088 |
| 0.4610 | 0.249337 | 1.168803 | 0.998108 | 0.00189 |
| 0.4612 | 0.249095 | 1.169890 | 0.999492 | 0.00050 |

With **arbitrary parity**, side lengths at least four and each odd side at least 65536, the gap is at least **$1/4000$ through $0.4612$**. The [column proof](WILSON_COLUMN_RETURNS.md) still gives stronger rates at smaller coefficients and allows small odd sides.

Gemini's Wave 13 supplied the tilted-sphere test, the idea of improving the invariant Glauber estimate by conditioning on one spoke, and the conditional recursion on 27 other pairs. Here we weight the remaining seven projections, keep the common two-coordinate component, use successive deletion for the covariance including the diagonal, and prove the transport estimate on the whole product of **closed balls**. The last point permits chord interpolation. The odd-period estimate in §6 uses actual raw-link couplings. There are no assumptions on a path expansion, measured correlation, or blocking approximation. The estimate is at bounded bare coefficient, well short of the continuum problem.

## 2. The eight-spoke law

At an even vertex orient all links from the odd endpoints to the center. Write $U_i$, $0\le i<8$, for the unit quaternions with opposite spokes in consecutive pairs. Join different unsigned axes, writing $i\sim j$. For one orientation of each of the 24 edges write $X_{ij}=U_i\bar U_j$. Each plaquette weight has the form $\exp(b W_{ij}\cdot X_{ij})$ with $W_{ij}$ the exterior pair at the diagonally opposite even center. For the local estimates allow any $|W_{ij}|\le1$. Reversing a pair conjugates the quaternion. Write $\mu$ for the star law. Simultaneous right multiplication is a symmetry. The joint pair map embeds the quotient, since the pair graph is connected. Its tangent metric at $U_i\eta_i$ is $\sum_{i\sim j}|\eta_i-\eta_j|^2$ counting each edge once. The largest eigenvalue of this graph Laplacian is eight. Thus for invariant $f$,
$$
           \Gamma_{\rm pair}(f)\ \ge\ \tfrac18\sum_i|\nabla_i f|^2.       \tag{1}
$$

Let $P_i$ integrate spoke $i$ conditionally and $Q_i=I-P_i$. Each conditional law is tilted Haar on $S^3$, with arbitrary field. Its round Poincaré gap is at least three. Here are details of the Route B test. In polar angle $\theta$ relative to a field of norm $H$, the weight is $\sin^2\theta\,e^{H\cos\theta}$. Put $L_0=\partial^2+(2\cot\theta-H\sin\theta)\partial$ and $L_1=L_0-2/\sin^2\theta$. For $\phi=\sin\theta\,e^{a\cos\theta}$,
$$
 -L_1\phi/\phi=3+(H+5a)\cos\theta-a(a+H)\sin^2\theta .
$$
Use $a=-H/5$ on the first angular sector. All higher sectors have larger potentials. For the nonconstant radial eigenfunctions differentiate the eigenvalue equation to get the operator $-L_1+H\cos\theta$ on their derivatives, and take $a=-2H/5$. In both cases division by $\phi$ and integration by parts leave a nonnegative weighted derivative square above three. Smooth angular modes and radial derivatives vanish at the poles as needed. Compact elliptic spectral decomposition proves the assertion. In particular $\sum_i\|Q_i f\|^2\le\frac13\int\sum_i|\nabla_i f|^2\,d\mu$.

## 3. A weighted estimate on the invariant functions

Put $g=B/4$. On freezing all spins except two adjacent ones, their maximal correlation is at most $g$. Indeed a unit-chord-Lipschitz expectation varies by at most $1/4$ times the field change by [the tilted variance bound](WILSON_STAR_GAP.md#2-a-variance-bound-for-the-linear-tilt). Thus the two successive conditional kernels contract chord constants by $g^2$. Their composition on one spin is a compact positive self-adjoint Markov operator with smooth kernel. Every positive eigenfunction in the sense of positive eigenvalue is smooth, and the nonconstant eigenvalues are at most $g^2$ by the Lipschitz bound. The norm on centered functions is the square of the maximal correlation. Nonneighbors are conditionally independent.

For $u_i=Q_i f$ and $u_j=Q_j f$ let $z_{ij}$ be their common projection on $\operatorname{ran}Q_i\cap\operatorname{ran}Q_j$ in the conditional two-spin space. It also equals that projection of $f$. With $\rho=g$ for neighbors and zero otherwise,
$$
 \begin{aligned}
 2\Re\langle u_i,u_j\rangle
 &\ge 2(1+\rho)\|z_{ij}\|^2-\rho(\|u_i\|^2+\|u_j\|^2),\\
 \|Q_j u_i\|^2&\le (1-\rho^2)\|z_{ij}\|^2+\rho^2\|u_i\|^2 .           \tag{2}
 \end{aligned}
$$
For a proof subtract the conditional constant and split the remaining space into the sum of the two centered one-variable spaces and its orthogonal complement. The sum is closed by $\rho<1$. Off the complement $u_i$ has the form $(I-P_i)v$ with $P_j v=v$. For $T=P_jP_iP_j$ on this centered range, $0\le T\le\rho^2 I$. The two squared norms of $(I-P_i)v$ and $Q_j(I-P_i)v$ are the forms of $I-T$ and $T(I-T)$ respectively. This gives the second bound, and Cauchy on the reduced parts gives the first. It also gives the simpler lower bound $-\rho\|u_i\|\|u_j\|$ for the real cross term. Integrate the conditional estimates over the spectator spins.

For positive weights $w_j$, the gap of $\sum w_j Q_j$ on a pinned graph is at least the smallest eigenvalue of $\sqrt W(I-gA)\sqrt W$, with $W=\operatorname{diag}(w_j)$ and adjacency $A$. Expand the squared norm of the sum applied to $f$ and use the simpler cross bound on each edge with vector entries $\sqrt{w_j}\|Q_j f\|$. The operator inequality $L^2\ge\lambda L$ proves the claim by spectral calculus. The nullspace consists of constants by equivalence with product Haar.

Now suppose $f$ is invariant. Given $U_i$, $u_i$ has conditional mean zero by simultaneous right invariance and its zero full mean. On the seven remaining spins put weight one on the opposite spin and $w=1/(1-g)$ on the six neighbors. The matrix just described has bottom eigenvalue
$$
        a=w(1-4g),\qquad
        l=\tfrac12(1+a-\sqrt{(1-a)^2+24wg^2}).
$$
Indeed its positive ground vector is constant on the six neighbors by symmetry. Summing (2) over unordered pairs in the square of $\sum_i Q_i f$ gives
$$
 \begin{aligned}
 \left\|\sum_i Q_i f\right\|^2
 &\ge (1-6g-6wg^2)\sum_i\|u_i\|^2+
                  \sum_i\sum_{j\ne i} w_{ij}\|Q_j u_i\|^2\\
 &\ge (1-6g-6wg^2+l)\sum_i\|u_i\|^2 ,
 \end{aligned}
$$
where $w_{ij}=w$ on neighbors and one otherwise. The weight follows from $(1+g)/(1-g^2)=w$. This subspace is invariant under the projections. By spectral calculus and (1) a pair Poincaré lower bound is
$$
                    \lambda=\tfrac38(1-6g-6wg^2+l).                  \tag{3}
$$

## 4. Computing the covariance upper bound

Fix the source pair $02$ and a unit linear component $H$ of $X_{02}$. Pin $U_0=1$ by right invariance. In this representation $H$ is linear in spin 2. For a test $F$ with coordinate chord constants $c_i$ we need $|\operatorname{Cov}(H,F)|\le\sum r_i c_i$. The [one-spin comparison and recursion](WILSON_COLUMN_RETURNS.md#2-a-recursion-for-a-perturbed-spin) give the following explicit row. Let $U$ now denote a subset of the seven remaining indices. Use the constants $g,d,C=g^2-d/4$ from that note at $B$ and $R_U=(I-g A_U)^{-1}$. For each $i\in U$ take as leaves the largest other unsigned axis still present among the neighbors, giving $q\le2$. Put
$$
  r(U,i)=\frac{1}{4[R_U(i,i)^{-1}+q C]}
       \left(e_i+g\sum_{j\sim i,\ j\in U} r(U\setminus\{i\},j)\,4\right).
                                                                        \tag{4}
$$
Here $e_i$ is a coordinate row. The source is a field of unit strength **in the log density**. Thus the root starts at $1/4$, and each new conditional change carries the factor $B$ on the covariance estimate of its child. Equivalently divide the recursion with field displacements at $B$ by $B$ after making all upper replacements. This remains valid at $b=0$. In the leaf proof $h\le5$, the center-to-leaf coefficient can be any $\tau\in[0,b]$ since multiplication by a quaternion of norm at most one is a scaled isometry. The curvature bound there uses $(b h)^2\tau^2/(8+(bh)^2+\tau^2)$ and $2bh\tau/(8+(bh)^2+\tau^2)$, both bounded by the same endpoints. Only $T<1$, $25B^2<8$, $2d<1$ and the row inequalities are needed. They are checked directly. Use $r=r(\{1,\dots,7\},2)$, extended by zero at 0, and also its permutation interchanging $0,2$ and $1,3$ by pinning $U_2$ instead.

Let $y_{ij}$ bound the operator norm of the real $4\times4$ covariance block of $X_{02},X_{ij}$, allowing also the four opposite pairs as intermediate tests. Initially use $\min_r(r_i+r_j)$ for all pairs, including $02$. In particular the diagonal is estimated for the **interacting marginal**. A conditional one-spin variance bound alone would not justify $1/4$ here.

For an oriented target $ae$ with $e\notin\{0,2\}$, integrate $U_e$ conditionally. Its mean is $p(|h|)h$, where $h=b\sum_{j\sim e} W_{ej} U_j$ in consistent orientations, and $p(x)=I_2(x)/(x I_1(x))$ extended by $1/4$. Split at a constant $p_0\ge0$. In $p_0 U_a\bar h$ the term from $j=a$ is constant and all others are components of pairs $aj$ with coefficient norm at most $B p_0$. Write $J=\{j\sim e,\ j\ne a\}$. For the remainder $(p(|h|)-p_0) U_a\bar h$ the chord costs at $j\in J$ and at $a$, respectively, are bounded by
$$
 \begin{aligned}
 L_k&=B\max_{0\le x\le6B}\max\{|p(x)-p_0|,|p(x)+xp'(x)-p_0|\},\\
 L_a&=\max_{0\le x\le6B}\min(5B,x+B)(|p(x)-p_0|+B|p'(x)|).
 \end{aligned}                                                         \tag{5}
$$
For a nonedge $ae$ replace $L_a$ by $\max x|p(x)-p_0|$. The first bound is the derivative of the radial map on a ball. For the second, write $h=bW_{ea}U_a+h_*$ and interpolate the two values of $U_a\bar h=b\bar W_{ea}+U_a\bar h_*$ affinely, **keeping the constant term**. Along this segment the speed is $|h_*|$ times the input chord, its norm $x$ satisfies $|h_*|\le5B$ but need not satisfy $|h_*|\le x+B$ in the interior. To justify (5) instead interpolate the two squared radii linearly and call their square root $x$. This bounds the norm on the affine segment, obeys $|h_*|\le x+B$ by both endpoints, and satisfies $x|x'|\le B|h_*|$ times the input chord by the constant-term expansion. Differentiate the product of $p(x)-p_0$ with the affine segment. The resulting two terms give (5), including zero by continuity.

Update by taking the minimum of the old bound and all available bounds
$$
              Bp_0\sum_{j\in J}y_{aj}
                   + r_a L_a+L_k\sum_{j\in J}r_j .                    \tag{6}
$$
Try either orientation, either pin and $p_0=0.162,0.163,\ldots,0.225$. Twelve simultaneous passes suffice. Each pass is an upper bound by induction. By symmetry every source edge has the same bound $K$ on the sum over the 24 **contact** targets. The Schur test on the block norms bounds the covariance operator by $K$.

The replay uses Arb with 4096 subintervals for (5). For $z=x^2/4<2$ it computes $f_j=\sum_{m\ge0} j! z^m/(m!(m+j)!)$ through order 16 with a tail below one hundredth of the final term in magnitude, by the decreasing term ratios. Use $p=f_2/(4f_1)$, $-p'=x(p^2-f_3/(24 f_1))$ and $p+xp'=1-3p-x^2 p^2$. The first two derivative eigenvalues are nonnegative and at most $1/4$ by the tilted covariance estimate. The recorded integer bounds are in units of $10^{-10}$.

## 5. Chordal transport

For a straight path of inputs with velocity $h$ the derivative of $\mu F$ is $b\operatorname{Cov}(F,h\cdot X)$. By (3) and (6) its square is bounded by $B^2 K\|h\|^2\mu\Gamma_{\rm pair}(F)/\lambda$. On the compact smooth quotient solve the weighted Poisson equation for the centered score, with mean-zero potential. Existence follows from the Poincaré estimate and elliptic regularity. The potential gradient transports the density by the continuity equation. Testing with the potential bounds its mean squared speed by $B^2 K\|h\|^2/\lambda$. The smooth flow therefore couples the endpoints with mean squared chord cost at most $\alpha^2\|h\|^2$, where
$$
                       \alpha=B\sqrt{K/\lambda}<1.
$$
All intermediate inputs are admissible. The estimate does not require a geodesic-to-chord conversion on the exterior.

## 6. Transfer and odd spatial periods

Take a time ring of even length $2m\ge4$ and compare two conditional Wilson laws with arbitrary fixed spatial data at time zero. Let $V$ be the spatial volume, $d(t)$ circular distance from zero and put $w(t)=e^{2\gamma d(t)}$ for $0<\gamma<-\log\alpha$. Price a raw link at its time midpoint. Let $D_*$ be the infimum of expected weighted sum of squared raw-link chords over couplings of the two laws.

For each odd spatial direction choose a seam, writing coordinates $0,\ldots,M_i-1$ with the seam between last and first. Choose as active centers all sites of even coordinate sum away from time zero and away from the two endpoint layers of each odd seam. Active stars are disjoint. Every face touching an active star has the pair description and does not cross an odd seam. The opposite even center may be inactive. The pairs used at inactive sites use only unupdated links. Among those pairs each raw link belongs to at most one of these even centers, since seam-crossing links are never used.

Keep all exterior links fixed in a coupling and couple the conditional laws inside to minimize the expectation $S_*$ of the sum of weighted squared pair distances over active stars. Compactness gives a minimizer. Updating one active star by the coupling of §5 preserves its marginals, so its existing mean cost is at most that resampling bound. Sum these individual inequalities. Every incoming pair occurs just once, and the times of adjacent centers differ by at most one. With $\theta=e^{2\gamma}\alpha^2<1$ and $S_{\rm ext}$ the weighted sum over the required inactive pairs,
$$
           S_*\le\theta (S_*+S_{\rm ext}),\qquad
           S_{\rm ext}\le8e^\gamma D_{\rm ext}.
$$
Here $D_{\rm ext}$ is the weighted squared distance of the unupdated links. The second inequality uses $|X_{ij}-X'_{ij}|=|Q_i-Q_j|$, $Q_i=\bar U_i U'_i$, and graph Laplacian norm at most eight applied to $Q_i-1$. A partial graph has no larger energy. Such conditional couplings can be chosen measurably by compact optimal transport, or by taking limits of finite partitions on these compact spaces.

Recover original frames at each updated star by making one uniformly chosen spoke agree and giving it a common independent Haar value. This preserves both conditional laws by the independent right symmetries. The conditional mean raw squared distance is $(2/8)\sum_{i<j}|Q_i-Q_j|^2$ over **all** pairs. The complete graph Laplacian on the mean-zero space is eight and the contact graph has minimum there six. Thus the cost is at most one third of the contact cost, before moving the weights to link midpoints. The resulting total raw cost is bounded by
$$
         C_\gamma D_{\rm ext},\qquad
         C_\gamma=1+\tfrac83 e^{2\gamma}\theta/(1-\theta).
$$
Start with a minimizing raw coupling and average over uniform seam choices. Except on links incident to time zero, each link is uncovered with probability at most $p=\sum_{M_i\ {\rm odd}}3/M_i$ by counting endpoint layers. The time-zero exception costs at most $20e^\gamma V$ directly. Consequently $D_*\le C_\gamma(pD_*+20e^\gamma V)$. For even sides $p=0$. In the stated odd range the replay checks $9 C_\gamma<65536$ at $\gamma=1/4000$ using the largest row. In both cases $D_*$ is bounded independently of $m$.

A Lipschitz reading at the opposite time therefore has conditional-mean oscillation $O_{F,V,\gamma}(e^{-\gamma m})$ by Cauchy. For a positive excited transfer eigenvalue $\rho$ use the corresponding real eigenfunction divided by the Perron function as the reading. Smooth positivity makes this ratio Lipschitz at fixed spatial volume. Reflection and positivity give a term $\rho^m/\operatorname{Tr} P^{2m}$ in the centered covariance, with all remaining terms nonnegative, where $P$ is the Perron-normalized transfer. This follows by the spectral expansion and the unit matrix element between vacuum and excited vector. Taking roots as $m\to\infty$ gives $\rho\le e^{-\gamma}$. In the even case take the limit $\gamma\uparrow-\log\alpha$. The proof uses the entire physical transfer, without a restriction to any electric sector.

Run `python3 -B scripts/wilson_star_return_gap.py` and repeat with `--bits 256`. Both outputs agree with the linked record. The analytic inequalities here require independent mathematical review.
