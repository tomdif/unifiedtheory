# An explicit lower bound for pinned quadratic fluctuations

23 December 2026 · [Locality](WILSON_SYM27_LOCALITY.md#7-uniform-pinned-locality) · [Finite penalty bounds](WILSON_SYM27_SOFT.md) · [Polynomial verifier](scripts/wilson_sym27_pinned.py) · [Record](data/wilson_sym27_pinned.json)

## 1. A sharp constant with the fine gauge term

In one Bloch cell of $2^4$ sites, let $P$ be the linearized 27-path block map on links and $D_f$ the gradient of site fields that vanish at the coarse site. Write $\mathfrak Q_j$ for the depth-$j$ quadratic precision in these cell coordinates. All couplings have been divided by the common coefficient. With any previous sequence of penalties at least four, including exact constraints, and a next penalty $\alpha\ge4$, we have
$$
 \boxed{\ \mathfrak Q_j+\alpha P^*P\succeq \tfrac12 I
                          \quad\text{on }\ker D_f^* .\ }               \tag{1}
$$
For an exact next constraint restrict (1) to $\ker P\cap\ker D_f^*$. With the conventional fine gauge term, the uniform **best** lower bound on the full link space is
$$
 \mathfrak Q_j+\alpha P^*P+D_fD_f^*\succeq\mu I,\qquad
 \sum_{a=0}^4\frac{\binom4a}{4a-\mu}=0,\quad
                  0.43044114<\mu<0.43044115 .                          \tag{2}
$$
Here $\mu$ is the root in $(0,4)$. It is attained on a fine gradient at coarse momentum zero, also for an exact constraint. This proves an explicit size-independent constant for the **pinned** problem. The unpinned low momenta still have quadratic precision tending to zero.

To see the fine-gradient assertion, note that $\mathfrak Q_j D_f=P D_f=0$. On the range of $D_f$, (2) concerns the positive eigenvalues of $D_f^*D_f$. For any Bloch momentum, taking the modulus of the 15 input values only decreases the energy when compared with the zero-momentum problem, by the reverse triangle inequality on each link. At zero momentum this is the Laplacian on the binary cube with both parallel edges, with a Dirichlet condition at the coarse vertex. The unrestricted eigenvalues are $4a$ with multiplicities $\binom4a$ by the sign characters, all of squared modulus $1/16$ at the coarse vertex. The Dirichlet determinant is the corresponding cofactor, equal between eigenvalues to the full determinant times $\tfrac1{16}\sum_a\binom4a/(4a-\mu)$. The Dirichlet matrix is positive. The strictly increasing sum goes from $-\infty$ to $+\infty$ on $(0,4)$ and has opposite signs at the stated rational endpoints. This proves the assertion once (1) is established.

## 2. The two parts of the pin

Use midpoint frames and the [alias definitions](WILSON_SYM27_STIFFNESS.md#2-the-symbol-and-covariance-recursion). At a real nonzero coarse momentum $k$ let $r_i=\sin(k_i/2)$, $S=\sum_i r_i^2$, $\Pi$ the orthogonal projection on $r^\perp$, and $\Pi_L=I-\Pi$. For each fine alias $p=k/2+\pi\epsilon$ write $x_i=\sin(p_i/2)$, $T=\sum_i x_i^2$. The block on that alias is $G/2$ with $Gx=r/2$.

For $a\in\ker D_f^*$ split $a=u+v$ orthogonally into the remaining pure gradient and the part transverse on each fine alias. All gradients map to the coarse gradient line, with squared singular value
$$
             \gamma=\frac{S}{16}\sum_\epsilon\frac1{T_\epsilon}
                       \ge \frac14.                                   \tag{3}
$$
Indeed for $k\in[-\pi,\pi]^4$ let $t$ be $T$ on the low alias $p=k/2$. It is the minimum of the $T_\epsilon$. If $t\le1/2$ then $S\ge4t(1-t)$ and the sum is at least $1/t+15/4$. The product is at least four. If $t\ge1/2$, use $S\ge2t$ and $\sum 1/T_\epsilon\ge8$ by the mean $T=2$. The kernel within the sixteen gradients is precisely the 15-dimensional range of $D_f$, so $\|u\|^2\le4\|Pu\|^2$.

Write $E(v)=\langle v,\mathfrak Q_j v\rangle$. By (2) of [the finite penalty calculation](WILSON_SYM27_SOFT.md#1-recursion-and-sharp-penalty-threshold), the modal precisions are bounded below by
$$
 \tau(T)=\frac{4T}{1+17T/25+7T^2/200},\qquad
 f(T)=1/\tau(T)=\frac1{4T}+\frac{17}{100}+\frac{7T}{800}.                \tag{4}
$$
The inverse decreases on $(0,4]$. The proof splits the available energy in half. We will show
$$
 \tfrac12\|u\|^2\le4\|\Pi_L Pa\|^2+\tfrac12 E(v),\qquad
 \tfrac12\|v\|^2\le4\|\Pi Pa\|^2+\tfrac12 E(v).                         \tag{5}
$$
This allocation counts each component of the pin exactly once.

## 3. Controlling the coarse gradient produced by transverse modes

First the unweighted estimate is
$$
       \|\Pi_L P|_{\rm fine\ transverse}\|^2\le\frac{283}{1680}
                                                     <\frac{17}{100}.    \tag{6}
$$
Here is an integer certificate description. Use $v_i=r_i^2$ in this paragraph only, and $D_i,W_{ij},\mathcal E,L,L_-$ from [the integer representation of $GG^*$](WILSON_SYM27_STIFFNESS.md#3-exact-reduction-to-integer-polynomials). Set $d=\mathcal E L$, $e=\mathcal E L_-$ and
$$
       A=\sum_i v_i\mathcal E D_i
             +2\sum_{i<j}v_i v_j\mathcal E W_{ij}.
$$
The full squared row norm is $r^\top PP^*r/S=A/(288S)$. Subtract (3), which is $2Se/d$. The verifier checks the 20,736 nonnegative Bernstein coefficients in degree eleven per variable of
$$
                283\,(288 S d)-1680\,(A d-576 S^2 e).
$$
Equality holds at the single-axis corner $k=(0,0,0,\pi)$ and its permutations.

A sharper estimate for the one low alias gives
$$
                       \|\Pi_L Pv\|^2\le E(v)/8.                       \tag{7}
$$
For $t\ge1/2$ this follows from $(17/100)f(1/2)<1/8$. Suppose $0<t<1/2$. Write $G=\operatorname{diag}(\cos(p_i/2)) M$ on the low alias. We have $Mx=x$ and $(1-t)I\preceq M\preceq I$. For the latter,
$$
 I-M=\sum_{i<j}w_{ij}(x_i e_j-x_j e_i)(x_i e_j-x_j e_i)^\top,\qquad
 w_{ij}=\int_0^1\prod_{\ell\ne i,j}(1-s x_\ell^2)\,ds\in[0,1].
$$
This is the off-diagonal formula and the diagonal identity follows from $Mx=x$ by continuity. Replacing all weights by one gives $tI-xx^\top$. Now $r^\top G v_0=2x^\top (I-\operatorname{diag}(x_i^2)) M v_0$ for the low transverse component. The identity part vanishes. Using $S\ge4t(1-t)$, the squared low row norm for $\Pi_L P$ is at most $t^2/(4(1-t))$. Each other alias has $T\ge1-t$. Since the output here is one-dimensional, the squared dual norm of the row in the energy metric is bounded by
$$
 \frac{17}{100} f(1-t)+\frac{t^2}{4(1-t)}(f(t)-f(1-t))
 \ \le\ \frac{17}{100} f(1-t)+\frac{t(1-2t)}{16(1-t)^2}<\frac18.
$$
For the last inequality put $s=2t$. After multiplying the positive difference by $640000(1-t)^2$ the degree-four Bernstein coefficients in the unnormalized basis are $33352,66932,35346,3423,1657$. This proves (7). Hence
$$
 \|u\|^2\le4\big(\|\Pi_L Pa\|+\sqrt{E(v)/8}\big)^2
            \le 2(4\|\Pi_L Pa\|^2+E(v)/2)
$$
by Cauchy–Schwarz. This is the first part of (5).

## 4. Transverse directions

If $t\ge1/3$ then $\tau(T)\ge\tau(1/3)>1$ and there is nothing further to pay. Otherwise split $v=v_0+v_h$ into the low alias and the rest. The high precision is at least $\tau(2/3)>9/5$. Put $s=(1-t)^3$. The map $P_0=\Pi P|_{v_0}$ between the three-dimensional transverse spaces has minimum singular value at least $\sqrt{s}/2$. Indeed $G$ has minimum singular value at least $(1-t)^{3/2}$ by the bounds on $M$ and on the diagonal. Taking distances to the line $Gx=r/2$ preserves this lower bound relative to the input distance to $x$.

By [the weighted contraction](WILSON_SYM27_STIFFNESS.md#3-exact-reduction-to-integer-polynomials), $\Pi PP^*\Pi\preceq\Pi/4$. As $P_0 P_0^*\succeq s\Pi/4$, the map $P_h=\Pi P|_{v_h}$ has norm at most $\sqrt{1-s}/2$. Completing the square, or using the scalar inequality $\|x\|\le\|x+P_h y\|+\|P_h\|\|y\|$, gives
$$
  4\|P_0 v_0+P_h v_h\|^2+\tfrac25\|v_h\|^2
    \ge \frac{2s}{7-5s}\|v_0\|^2 .
$$
The high half-energy pays $\tfrac12+\tfrac25$ per squared high component. The low half-energy pays at least $8t/5$ since $1+17t/25+7t^2/200\le5/4$. Finally
$$
                       \frac{8t}{5}+\frac{2s}{7-5s}\ge\frac12 .
$$
With $x=3t$ the difference times $810(7-5s)$ has the six nonnegative degree-five Bernstein coefficients $810,1269,351,684,1421,629$. This proves the second inequality in (5). The zero momentum case follows by continuity of the quadratic forms and of the projection onto $\ker D_f^*$, since $D_f^* D_f$ is uniformly positive. Equivalently only the low constant mode maps through the block at zero momentum and its squared singular value is $1/4$. Adding (5) proves (1).

## 5. Reproduction

~~~sh
python3 -B scripts/wilson_sym27_pinned.py | cmp - data/wilson_sym27_pinned.json
~~~

The earlier [finite penalty certificates](WILSON_SYM27_SOFT.md#5-reproduction-and-scope) and [symbol certificates](scripts/wilson_sym27_stiffness.py) enter the proof. The new tests are exact integers and rationals. Extending the pinned estimate to the true interacting effective actions requires bounds on their derivatives beyond the quadratic part.
