# Local series for a whole stationary history with the exact curvature rate

26 December 2026 · Proof for review · [Regular saddle](WILSON_ISOTROPIC_SADDLES.md) · [Absolute minimum](WILSON_ISOTROPIC_MINIMUM.md) · [Linear estimates](WILSON_ISOTROPIC_CURVATURE.md)

## 1. Result

Use the isotropic 79-path $SU(2)$ Wilson stack with the common normalized classical prices of the first link. We strengthen the estimate for real maximum curvature to an **absolute coefficient bound** in final-field variables. This is useful when a renormalization step produces a small signed local action that must be followed through many subsequent classical eliminations.

Use the open and closed path words of [the saddle proof §2](WILSON_ISOTROPIC_SADDLES.md#2-a-uniform-analytic-branch). Their coefficient norm at $\sigma,r>0$ sums absolute coefficients with the factor $e^{\sigma l}r^k$ for $l$ ordinary link steps and $k$ face insertions $F=\operatorname{Im}U_p$. For a family of rooted quantities take the supremum over origins in the output cell and over the bounded component labels. For actions sum all coefficients assigned to one translated output base. Paths are on the cover with periodization afterwards. Each word represents a quaternion, and all projections and conjugations act complex linearly in the quaternion basis.

Let $i\le j$ be arbitrary levels, write $n=2^{j-i}$, prescribe $U^j=V$, and take the minimizing prefix. Use the simultaneous tree frame throughout. Write $X_i$ for the one-step change from the pullback, so that
$$
                  U^i_e=\exp X_{i,e}\ \bar U^i_e(U^{i+1})
                    \qquad(i<j).
$$
Use the identity and a single directed upper link for the two types of pullback. The pin error below is the normalized error closed by the inverse observed link.

**Theorem.** There exist $\sigma,r_*>0$ independent of $i,j$ and the volume such that for $0<r\le r_*$ every field in the prefix has word representations at $\sigma,r$ in the last variables satisfying
$$
 \begin{aligned}
   \|F(U^i)\|_{\sigma,r}&\le C n^{-2}r,\\
   \|X_i\|_{\sigma,r}+\|\text{pin error from }i\text{ to }i+1\|_{\sigma,r}
                                           &\le C n^{-2}r \quad(i<j),\\
   \|U^i_e\|_{\sigma,r},\ \|(U^i_e)^{-1}\|_{\sigma,r}
                                           &\le e^{\sigma+Cr}.        \tag{1}
 \end{aligned}
$$
The first two lines start in degree at least one. The difference of the first line from the specific linear extension $[P_{i,j-i}]_V F(V)$ has degree at least two and norm at most $C n^{-2}r^2$, using the **face-to-face** kernels of [the linear proof (2)](WILSON_ISOTROPIC_CURVATURE.md#1-results). These are not the link interpolation matrices of the tangent section.

For any fixed source radii $\sigma_0,r_0>0$, choose the output radii smaller if necessary. A translated source $H$ of norm $B$ there at the source and minimum face degree $k$ obeys, including the full sum over lower sites,
$$
       \boxed{\displaystyle
        \|H(U^i(V))\|_{\sigma,r}\le
                        B n^{4-2k}(Cr/r_0)^k .}                       \tag{2}
$$
Here $C$ can be fixed before the last reduction in $r$. In particular any degree-three source can be followed through $h$ steps at cost $O(4^{-h})$ with just one choice of radii made at the start.

## 2. One-step series with spare radius

Choose a final regular radius small enough that all prefix endpoints lie in the regular neighborhood. Every prefix is optimal there by replacement. The step from $l+1$ to $l$ is therefore the regular stationary interpolation for input $A_l$. Use the one-step implicit equations on that input, uniformly in $l$, with a fixed margin in the radii of its regular series. We record exactly what will be used.

* The link shifts $X_l$ and closed pin errors have degree at least one in $U^{l+1}$ with norm $\le C b$ at some fixed exponent $\tau>0$ and radii $0<b\le b_0$.
* In those variables a representation exists of
  $$
                F_l=[P_{l,1}]_{U^{l+1}} F_{l+1}+E_l,\qquad
                   \deg E_l\ge2,\quad \|E_l\|_{\tau,b}\le C b^2.       \tag{3}
  $$
  Write $F_l=F(U^l)$.

To see these facts, use the fixed-stack coefficient iteration in [§3 of the saddle proof](WILSON_ISOTROPIC_SADDLES.md#3-a-fixed-group-and-the-constants-that-can-depend-on-its-size), now with just one step. The incoming $A_l$ has a common radius and exponent by the large-group construction. Its signed series starts with three insertions. At the pullback and at shifts of size at most $C_0 b$ its marked gradient has order two and Lipschitz size $O_{C_0}(b)$, by keeping a fixed fraction of the original radius and exponent. In detail each incoming step costs at most $e^{\tau+C_0 b}$ and each local face costs $C(1+C_0)b$. Choose these strictly below the original weights, then the spare factors absorb the two-mark counts. Thus the same inverse iteration gives the shifts, with no need that one step contract the incoming action. Each pin law is analytic in the closed comparison near one. The derivative of the stationary map at identity is the physical interpolation. Shortening the two paths surrounding the first insertion, dividing the difference of rows vanishing on exact curls by $d_2$ and using the ordered cube identity give (3) as in that proof. All reductions of $\tau,b_0$ here are for a single step. The resulting solution agrees with the actual prefix in the tree frame by local uniqueness and closeness to the one-step pullback.

## 3. A telescoping identity before substitution

Fix $i$ and one lower face. For $m=i,\ldots,j$ use $P_{i,m-i}$ at the prescribed offset, taking the identity for $m=i$. Its absolute exponential row sum at some fixed exponent is $\le C 4^{-(m-i)}$. In the common ancestor frames put
$$
                     Z_m=[P_{i,m-i}]_{U^m} F_m .
$$
Then $Z_m-Z_{m+1}$ has a representation **in the level-$(m+1)$ variables alone** of degree at least two and norm at most
$$
                     C4^{-(m-i)} b^2                                \tag{4}
$$
at a fixed exponent and all $0<b\le b_0$ small enough. The same exponent and $b_0$ work for every pair $(i,m)$.

Here are the coefficient estimates behind this upgrade of [the real comparison (8)](WILSON_ISOTROPIC_SADDLES.md#5-recovering-the-exact-power-without-multiplying-constants). Replace the level-$m$ transports by the one-step pullback and use (3) at their terminal faces. A length-$l$ ordinary path differs from its projected one by a sum of norm at most $C l b\,e^{(\tau'+C b)l}$, by telescoping with the shifts, at a smaller exponent $\tau'$. The terminal face has norm $O(b)$. The error $E_m$ itself already has order two. Change each projected and concatenated transport to a shortest one. This costs at most a quadratic polynomial in the two lengths times the insertion weight $b$ and the ordinary transport weight, with the remaining linear face charged separately. Choose $\tau'$ and $b_0$ small compared with all original exponential bounds. These estimates retain the factor $4^{-(m-i)}$.

The ordinary difference of the composed and direct linear rows vanishes on exact upper curls by stationary composition. Its exponential norm at a fixed smaller exponent is bounded by $C4^{-(m-i)}$, since the projection of a displacement of length $l$ has length $\le l+4$. The one-slot exterior division is a bounded linear map to a smaller fixed exponent. Lifting and applying the ordered cube identity and path swaps gives order two with (4). This uses no repeated division of an already reduced row from the preceding scale. Each comparison starts with the original uniform linear estimates.

Denote the resulting expressions by $D_{im}$. Thus the following is an equality on the regular solution, with the terms on the right in specified, possibly different, variables:
$$
        F_i=[P_{i,j-i}]_V F(V)+\sum_{m=i}^{j-1}D_{im}(U^{m+1}).      \tag{5}
$$
In particular no unknown level-$i$ variable occurs on the right.

## 4. Descending construction

Use an exponent $\tau_1>0$ and upper radius $b_1>0$ common to §§2–3. In the final variables choose $\sigma<\tau_1/2$ small enough for the transported last-level linear rows, including both ordinary paths. Take $r$ small. Suppose all strictly higher fields have been represented as open links of norm at most $e^{\tau_1}$ and faces of norms $b_l\le b_1$, starting at one insertion. For any level-$l$ series in §§2–3 one can substitute these representations by absolute convergence. Explicitly each ordinary step costs at most $e^{\tau_1}$ and each insertion costs at most $b_l$. Distinct representations for the face at a link product and the one used as an insertion are allowed: they must agree on evaluation. Use (5) as the definition of the new face series. Its norm $b_i$ obeys
$$
       b_i\le C_0 4^{-(j-i)} r+
               C_1\sum_{m=i}^{j-1}4^{-(m-i)}b_{m+1}^2 .              \tag{6}
$$
Take $C_0\ge1$. If $b_l\le2C_0\,4^{-(j-l)}r$ at the higher levels, the sum including $C_1$ is bounded by
$$
       16 C_1 C_0^2\,4^{-(j-i)} r^2
                           \sum_{k\ge0}4^{-k}.
$$
This proves the same bound at $i$ for small $r$ and the asserted quadratic remainder. The shift and closed pin series at $i$ cost at most $C b_{i+1}$. The pullback for a given link uses at most one link at each preceding ancestor. Consequently along that chain the open-link norm is at most
$$
                \exp\left(\sigma+C\sum_{l=i+1}^j b_l\right)
                    \le e^{\sigma+C' r}\le e^{\tau_1}.
$$
The inverse has the same bound by word reversal. This closes the simultaneous induction. The choices can be fixed at $r_*$ and then restricted to smaller radii by degree, using the explicit quadratic remainder for the first line. All equalities hold on evaluation by (3)–(5) and the true one-step solutions.

Now take $\sigma,r_*$ also small enough that $\sigma+C' r_*<\sigma_0$ and $C r_*<r_0$. Substitution into a word of degree $k'\ge k$ costs at most its original weight times $(C n^{-2}r/r_0)^{k'}$. There are $n^4$ choices of the lower base in one coarse cell. This proves (2), without a constant inside the power of $n$ depending on how many groups there were.

## 5. Complex evaluations and marks

A consequence is a common holomorphic domain. Use the two-dimensional matrix norm of complexified quaternions and the algebraic inverse on $SL(2,\mathbb C)$. Start at any real regular $V$ of sufficiently small curvature and displace each final link by a small complex left exponential, uniformly in all entries. With the displacement bound and real curvature both $\le\epsilon$, ordinary links and inverses have norms $\le e^{C\epsilon}$. The final face insertions are $\le C\epsilon$. Take these strictly below the weights in (1). The word representations define holomorphic histories. The true equations and link identities continue by uniqueness of holomorphic functions from the real open set, using the analytic pin branch. In particular for $N_i=2^{s-i}$ with final endpoint $s$,
$$
       \|1-U^i_p\|+\|X_i\|
                         \le C\epsilon/N_i^2,\qquad
       \|U^i_e\|,\ \|(U^i_e)^{-1}\|\le e^{C\epsilon} .                \tag{7}
$$
Use the positive scalar branch for the first comparison; its power series remains valid on the full polydisk since $F_i$ stays small. Omit $X_s$ at the endpoint. One can require (7) on a larger fixed polydisk than the one used for further differentiation.

At any fixed number $d$ of final-link derivatives, the bound for a face error, shift or pin error is $C_d N_i^{-2}$ with an exponential weight in the maximum distance of the marks from its final base. It holds summed over marks. Indeed a word with $l$ steps and $k$ insertions has at most $(l+4k)^d$ choices of positions counting repetitions. The marked faces may lose their small factors, but there are at most $d$ of them, and all others are bounded at a fixed fraction of the coefficient radius. The unused exponent and radius absorb these counts. Every position lies within distance $l+2$ of the base. Apply the same argument to the open-link bound to get $C_d$ there. This estimates derivatives in the actual tree frame for the background, independently of the section chosen to represent an inverse Hessian.

