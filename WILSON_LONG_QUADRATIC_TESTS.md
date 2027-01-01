# Cross products of neighboring link logarithms across the square-root scale

29 December 2026 · Proof for review · [Wall velocity](WILSON_LONG_LOG_VELOCITY.md) · [Consequence for potentials](WILSON_SUPERLINEAR_LOG_ROWS.md)

## 1. Result

Use the setting of [the wall velocity](WILSON_LONG_LOG_VELOCITY.md#1-representation-on-an-enlarged-cube), including $P,P^+$, $g=B^{-1}$, $s=\lfloor B^{99/100}\rfloor$, $L\le C B^{51/50}$, $m=B^{1/20}$, $\theta=B^{-2/5}$. For fixed bounded offsets $j(l)$ from links $l$ with both links in $P$, at $B^{4/5}\le r\le C L$ we claim
$$
  \boxed{\displaystyle
      \sum_l w_l a_l\times a_{j(l)}=O_p(B^{-107/100}),}             \tag{1}
$$
for deterministic $|w_l|\le C r^{-4}$ on a box of radius $C r$. We can restrict to $r\le s$ by partitioning larger boxes. No margin at the walls of $P$ is imposed. It suffices to work one orientation, offset and scalar component at a time. Write $Y$ for one such test. We perform the adjoint insertion (1) of the wall proof on the first log in the first factor of an even moment of $Y$, keeping the individual errors there.

## 2. Error before inserting the face adjoint

Consider (2) of the wall proof. The $O_p(g^2)$ error in $da$ there must be expanded one step further. By the local product of link exponentials it is $g^2$ times a fixed local cubic in $a$ plus $O_p(g^3)$. The cubic on **its own** has tests of scale $t\le s$ bounded by $C_p\ell^C(B^{-91/100}+m/t)$ by [the translated cubic estimate (5)](WILSON_LONG_LOG_VELOCITY.md#3-cubics-with-deterministic-offsets), and a corresponding bound with $t$ replaced by $s$ above that. Thus after $T$ this part of the error costs in fixed moments
$$
        C_p\ell^C\left(g^2(L B^{-91/100}+m L/s)+g^3 L\right)
                                                         =O(B^{-3/2}).
$$
The remaining log $a_{j(l)}$ is bounded in fixed moments, so this is sufficient.

The $g T Q_{\rm loc}$ term must be estimated **in the product**. Set $d_0=\lfloor B^{2/5}\rfloor$ and split the kernel at that distance by a cutoff equal to one at distances through $d_0$, zero beyond $2d_0$, Lipschitz constant $C/d_0$. For the near sum, separate by the displacement from $l$ to the face. Each contribution is a test of three translated log entries to which (5) of the wall proof applies, multiplied by $C K_3$ of the displacement. Summing costs
$$
          C_p\ell^C g d_0 (B^{-91/100}+m/r)=O_\ell(B^{-27/20})
$$
in the sense of the bound on its moment norm. Indeed $m/r\le B^{-3/4}$.

For the far sum before multiplication by $g$, write $Z_l=(T_{\rm far} Q_{\rm loc})_l$. It has bounds
$$
         Z_l=O_{p,\ell}(m L/s),\qquad
      Z_l-Z_{l'}=O_{p,\ell}(m/d_0)                                  \tag{2}
$$
on adjacent available links of the same orientation. For the value use dyadic $K_3$ shells and the test bound on $Q_{\rm loc}$ of the wall proof. The differenced kernel is at most $C K_4$ beyond radius $d_0/2$ by the cutoff and the reflected first differences of $T$, so the dyadic cost is the sum of $C_p m/\min(t,s)$ there. This proves (2). Partition the test into boxes of side $h=\lfloor B^{9/40}\rfloor$ and replace $Z_l$ in each by a common value at a deterministic available link in that box. This costs $O_{p,\ell}(m h/d_0)$ before $g$, by paths in the rectangular link grid. Against each constant use the deterministic test of the remaining log at scale $h$ after factoring out the constant, with Hölder and the weight factor $(h/r)^4$. The total far cost including $g$ is at most
$$
                   C_p\ell^C g\left(m h/d_0+m^2 L/(s h)\right)
                                                   \le C'_p\ell^C B^{-219/200}.
                                                                    \tag{3}
$$
Here the two powers in parentheses are at most $B^{-1/8}$ and $C B^{-19/200}$. This step uses no independence between $Z$ and the log test. All these bounds apply to the coefficient in front of the remaining power $Y^{2n-1}$ by using high moments.

## 3. Summing before estimating the residual

For each component of the remaining log put
$$
        W_i=\sum_l w_l T(l,i) a_{j(l)}^\gamma,\qquad
                     \|W_i\|_p\le C_p\ell\,\frac{m}{r}
                                      (r+|i-z|_\infty)^{-3},         \tag{4}
$$
where $z$ is the test center. Indeed for $i$ within distance $C r$ sum on dyadic $K_3$ shells centered at $i$, each costing $C_p m r^{-4}$. Beyond this range apply the deterministic test bound at radius $r$ with the extra distance factor. In particular
$$
  \sum_i \|W_i\|_p\lesssim_\ell m L/r,\qquad
  \sup_e \sum_i\|W_i\|_p K_3(i,e)\lesssim_\ell m/r^3,\qquad
  \sum_i\|W_i\|_p K_2(i,o)\lesssim_\ell m/r^2 .
$$
Use the $O(t)$ and $O(t^2)$ sums of those kernels on arbitrary radius-$t$ boxes.

Multiply the residual for $F_i^+$ in the first factor by $W_i$ and the appropriate rotation. The total fixed-moment cost is at most $C_p\ell^C m^2 L/(r s^2)$, whose exponent before logarithms is at most $1/10+51/50-4/5-198/100=-83/50$. The derivative on $O_i$ in the same factor uses the coefficient (3) of the wall proof multiplied by $W_i$, giving cost $O_{p,\ell}(m g^2 L/r+m g\theta/r^2)$. In the partner term the combined first velocity at $e$ now has moment bound $C_p\ell^C m/r^3$ by (4). The sum of the norms of the derivatives of $Y$ over the patch costs $C_p\ell^C(1+gL)$ as before. Thus the square root of the partner cost is at most $C_p\ell^C \sqrt{m(1+gL)}\,r^{-3/2}=O_\ell(B^{-233/200})$.

## 4. The leading derivative cancellation and its first error

The remaining term has the derivative on $a_{j(l)}$ inside the same factor. The scalar multiple of identity in (4) of the wall proof makes zero contribution to the cross product, by antisymmetry. Write $j=j(l)$, and choose $d_*=\lfloor B^{1/8}\rfloor$. We prove that the weighted first error costs at most
$$
        C_p\ell^C\big(g(d_*^4 m/r+d_*^{-1}+\theta+1/r)+g^2\big).     \tag{5}
$$
We spell out the order-$g$ coefficients because the absolute $O_{p,\ell}(g)$ estimate alone would be insufficient.

* For the leading input against $P_1$, after removing the scalar term the rotation is $O_e O_i^T-I$, $e$ a link of the measured patch. The path bound is $O_p(g(1+|i-e|))$. Thus the kernel after removing $g$ is bounded by
$$
                   C K_3(l,i) K_2(i,e) K_4(j,e).                   \tag{6}
$$
If $|e-l|>d_*/2$ its sum costs $C/d_*$ by $K_1(l,e)K_4(j,e)$ after summing in $i$ and bounded $|j-l|$. For the other $e$ and $|i-l|>d_*$, sum in $i$ to get $C/d_*$ and then use the logarithmic row sum of $K_4$. In the near region use the product on a path from $i$ to $e$ in the intersection, as in [the endpoint expansion](WILSON_SHORT_SUFFIX_EXPANSION.md#3-endpoint-rotations-in-either-comparison). Thus $O_e O_i^T-I$ is $g$ times a deterministic linear expression in the two sets of logs with coefficient sum $C t$ and error $O_p(g\theta t+g^2 t^2)$, $t=1+|i-e|$. Use $O_e=(R^{\rm small})^{-1}O_i R^{\rm large}$ so that $O_i O_i^T$ cancels before expansion. The extra $t$ for the error costs at most $C\ell^2$ in (6) by $K_3*K_1\le C\ell$ followed by the logarithmic sum of $K_4$. The retained linear entries are within $C d_*$ of $l$, and their absolute coefficient sum is bounded up to logarithms.
* For the correction velocity paired with $P_1$ the coefficient sum after removing $g$ is again bounded by (6), now with $K_2(i,e)$ arising from $\sum_k K_3(i,k)K_3(k,e)$. The same cuts apply. For the remaining $e,i$, inputs $k$ farther than $3d_*$ from $l$ contribute at most $C/d_*^2$ in this last convolution. Summing $K_3(l,i)$ to $d_*$ and using the $K_4$ sum gives cost $C\ell/d_*$. For nearer $k$ replace all rotations $O$ by identity with fixed-moment cost $C_p\ell^C\theta$ after removing $g$, leaving the same kind of deterministic linear expression in the larger logs.
* Pair the leading velocity with the first derivative error of the log, as in [the first-order expansion (3)](WILSON_SECOND_FORCE_TAIL.md#2-linear-part-of-the-derivative-error), valid on the enlarged sizes by the proof of (3) of the localized adjoint. After summing over the face $i$, the non-root coefficient bound is
$$
                     C K_2(l,e) K_4(j,k) K_3(k,e) .
$$
Here $k$ is the index of the linear log input. All relative rotations can be replaced by identity at cost $C_p\ell^C\theta$ before multiplying by $g$, by the bounded absolute convolution. The part with $|k-l|>d_*$ costs at most $C/d_*$ by $K_4(j,k)K_1(k,l)$. For the root the absolute estimate $C\sum_e K_2(l,e)K_3(o,e)\le C'K_1(l,o)$ averages to $O(1/r)$. The remaining derivative error costs $O_{p,\ell}(g^2)$ by the product sums of two $K_2$ kernels. The correction velocity against the derivative error also costs $O_{p,\ell}(g^2)$ by $K_1*K_3\le C\ell$, using the $g K_1$ bound for that part of the velocity.

Each surviving near term, after removal of $g$, has deterministic linear coefficients with absolute sum at most $C\ell^C$, and all input offsets within $C d_*$. Therefore their weighted contribution costs at most $C_p\ell^C d_*^4 m/r$ by the local log test at each offset separately. This proves (5). In particular $d_*^4 m/r\le C B^{-1/4}$. Combining §§2–4 with the even moment inequality, the largest error displayed is $O_{p,\ell}(B^{-219/200})$. Absorbing the fixed logarithms proves (1).

