# Finite penalties in the 27-path block map

23 December 2026 · [Route D, Wave 14](mass_gap_swarm_20261221/route_d_rg_bridge/WAVE14_BALABAN_MAYER_INDUCTION_AND_SLAB_EXIT.md) · [Constrained quadratic calculation](WILSON_SYM27_STIFFNESS.md) · [Exact polynomial and interval tests](scripts/wilson_sym27_soft.py) · [Record](data/wilson_sym27_soft.json) · [Independent path check](scripts/wilson_sym27_soft_check.py)

**Main correction for the induction.** The constrained quadratic kernel in Wave 14 §1 has the stated covariance bound. The integral studied in §3 has a finite penalty $\alpha b$ on the deviation of each retained link. If that integral is iterated, the same bound holds for all momenta and every depth **exactly when $\alpha\ge18$**. With $\alpha=4$ the first covariance at the zone corner is $37/9$ in Wilson units. An upper bound at every depth is $107/25=4.28$. The limiting fourth-order coefficient in the axial precision changes from $1/6$ to $-1/6$ at this penalty.

The calculation is at the quadratic level with the common action coefficient scaled out. Sections 3–4 give stronger probability estimates whenever the stated Gaussian domination holds. They do not establish that hypothesis for the full interacting blocked measure.

## 1. Recursion and sharp penalty threshold

Use the real midpoint frames of [the previous calculation](WILSON_SYM27_STIFFNESS.md#2-the-symbol-and-covariance-recursion), $r_i=\sin(k_i/2)$, $S=|r|^2$, $Q_0=4S I$ on $r^\perp$, and $A_j=4S Q_j^{-1}$ there for $k\ne0$. Work with one color. At the minimum of the pin cost $1-\operatorname{Tr}(V^{-1}F(U))/2$, its quadratic contribution divided by $b$ is $\frac{\alpha}{2}\|v-Pa\|^2$, where $P$ is the linearized map from fine to coarse links. In the Gaussian integral, $v=Pa+\alpha^{-1/2}\xi$ with independent unit white noise $\xi$. Equivalently minimize the sum of the two quadratic costs in $a$ and take the Schur complement. Fine gradients map to coarse gradients and every coarse gradient lifts. Thus the same calculation works on the transverse quotient and the added noise has covariance $\alpha^{-1} I$ there.

Write $\lambda=4/\alpha$, with zero corresponding to the exact constraint. For $p=k/2+\pi\epsilon$, $T=S(p)$, and the alias symbol $G$ of the linked calculation,
$$
 A_{j+1}^{\alpha}=\mathcal B A_j^{\alpha}+\lambda S I,\qquad
 \mathcal B A=\left.\sum_{\epsilon\in\{0,1\}^4}
                   \frac{S}{4T}G A(p) G^*\right|_{r^\perp},\qquad A_0=I.     \tag{1}
$$
This formula compares the classical quadratic parts at fixed common normalization. A scale-dependent action prefactor or a loop correction requires its own accounting.

We have $\mathcal B I\preceq(1-2S/9)I$ and $\mathcal B(S I)\preceq S I/4$. Hence $I$ is a supersolution when $\lambda\le2/9$. Conversely at $k=(\pi,\pi,\pi,\pi)$ all three transverse eigenvalues of $\mathcal B I$ equal $1/9$ by permutation symmetry and the exact corner evaluation. The first update is $1/9+16/\alpha$. This proves necessity. At $\alpha=4$ the lower bound $\mathcal B I\succeq(1-S)I$ makes $I$ a subsolution. Positivity gives monotonicity in depth downwards for $\alpha\ge18$ and upwards at $\alpha=4$.

Here and below matrix bounds with scalar right sides denote multiples of the identity. At all depths, with $s=S(k)$,
$$
 \begin{array}{ll}
  \alpha=4  & 1\ \preceq A_j^4\preceq 1+17s/25+7s^2/200\le107/25,\\
  \alpha=16 & A_j^{16}\preceq 1+s(s-2)^2/144\le 1+s/36\le 10/9,\\
  \alpha\ge18 & A_j^\alpha\preceq1,\\
  \alpha=\infty,\ j\ge1 & A_j^\infty\preceq 1-17s/36+s^2/16,\\
  \alpha=18,\ j\ge1 & A_j^{18}\preceq 1-s/4+s^2/16 .
 \end{array}                                                            \tag{2}
$$
Superscripts here label the penalty. They do not denote matrix powers. For intermediate penalties interpolate **in $\lambda$**, since the solution at every finite depth is affine in that variable. At all $\alpha\ge4$ the lower bound $1/65537$ from the exact constraint persists. For $4\le\alpha<\infty$ one also has $A_j^\alpha\succeq(4/\alpha)I$ by interpolation with the exact constraint. Upper bounds for constant $\lambda$ hold for a sequence with every noise coefficient at most that value, by positivity.

For the axis expansion $Q_j(q,0,0,0)_\perp=q^2+g_j q^4+O_j(q^6)$ use [the low alias expansion](WILSON_SYM27_STIFFNESS.md#4-a-positive-lower-bound-at-arbitrary-depth). The added ordinary covariance is $1/\alpha$, so inversion gives
$$
 g_0=-1/12,\quad
 g_{j+1}=g_j/4+1/8-1/\alpha,\qquad
 g_j=g_\infty+4^{-j}(g_0-g_\infty),\quad
 g_\infty=1/6-4/(3\alpha).                                                \tag{3}
$$
The bound $|A_1^\alpha-I|\preceq SI$ for $\alpha\ge4$ and the contraction of $\mathcal B$ give $\|A_\infty^\alpha-A_j^\alpha\|\le(4/3)4^{-j}S$ uniformly. This justifies passing to the axis coefficient. These changes affect the quadratic kernel before any one-loop determinant is considered.

## 2. Exact tests behind (2)

Use the [scalar reduction](WILSON_SYM27_STIFFNESS.md#3-exact-reduction-to-integer-polynomials). Write $D=2304\mathcal E L$, $N=16 S\mathcal E(F L_-)$, where $l=2T$, $L$ is the product of the sixteen $l$'s and $L_-$ omits the current one. The orbit scalar for $\mathcal B I$ is $N/D$, with permutations covering the other scalars. For $\mathcal B(S^i I)$ the numerator in the same units is
$$
         M_i=2^{4-i} S (\mathcal E L)\mathcal E(F l^{i-1}),
                    \qquad i=1,2,3.
$$
The scalar reduction applies to the **combined** polynomial before bounding, including negative coefficients. The verifier expands the following polynomials in the nonnegative basis of degree 13 per variable and checks all 38,416 coefficients per row with integers.
$$
 \begin{aligned}
 &(144-68S+9S^2)D-144N,\\
 &(9-2S)D-9N,\\
 &(144+4S-4S^2+S^3-36S)D-144N-4M_1+4M_2-M_3,\\
 &(200+136S+7S^2-200S)D-200N-136M_1-7M_2.
 \end{aligned}
$$
The first row bounds the first constrained update. Add $2S/9$ for the first $\alpha=18$ update and use monotonicity thereafter. The other three rows test $g-\mathcal B g-\lambda S\ge0$ for the displayed supersolutions with $\alpha=18,16,4$. They all dominate $A_0$. The script also checks the lower comparison and contraction.

## 3. A simultaneous defect estimate via a determinant

Consider an ordinary hypercubic periodic box of side $M\ge2$ and $V=M^4$ sites. Use three colors of a real centered face vector $F$ and $d_p=|F_p|^2/2$. For each test vector $u$ assume
$$
 \mathbb E e^{\langle u,F\rangle}\le
       \exp\!\left(\frac{\langle u,(C\otimes I_3)u\rangle}{2c b}\right),
 \qquad C=d Q_j^{-1}d^*,\qquad c,b>0 .                                \tag{4}
$$
Here $d$ is the ordinary linear curl, with zero output at zero momentum. Equation (4) holds with equality for the corresponding Gaussian at coefficient $cb$. It follows by the exponential moment argument for linear functions under the metric log-Sobolev inequality with constant $1/(cb)$ in the coordinates $Q_j^{1/2}a$, when $F=da$ is centered. Indeed the log moment $L(t)$ of a centered Lipschitz observable of constant $K$ satisfies $tL'(t)-L(t)\le t^2 K^2/(2cb)$ by the inequality applied to the exponential of half that observable times $t$. Integrating $(L(t)/t)'$ gives the assertion.

The three nonzero eigenvalues of $C(k)$ are those of $A_j(k)$ by $d(k)^* d(k)=4S I$ on the transverse space. The diagonal of the **projection** onto the curl image need not be $1/2$ for an individual momentum. On an axis its six entries are three ones and three zeros. After summing momenta, lattice translations and signed coordinate permutations equate all position-space face diagonals, also for every power $C^l$. That symmetry is what the proof uses.

Take a nonnegative convex upper profile $g(s)$ from (2), using the affine upper bound in the $\alpha=16$ row. For $0\le t<1/\max g$ set
$$
        L_g(t)=-\frac{3}{64}\sum_{a=0}^4 {4\choose a}\log(1-t g(a)).
$$
Then for any diagonal face weights $\Theta_{pp}=t_p$ in this interval,
$$
     \boxed{\displaystyle
      \log\mathbb E\exp\left(cb\sum_p t_p d_p\right)
                           \le\sum_p L_g(t_p).}                         \tag{5}
$$
In particular the two kinds of defect below may use different optimal tilt parameters.

**Proof.** Introduce independent standard Gaussians to linearize the exponential of the squared norm. Applying (4) conditionally and integrating the Gaussians bounds the log moment by
$$
 -\tfrac32\log\det(I-\Theta^{1/2}C\Theta^{1/2})
      \le \tfrac32\sum_{l\ge1}\operatorname{Tr}(\Theta^l C^l)/l .
$$
For completeness the trace comparison follows by taking $X=C^{1/2}$, $Y=\Theta^{1/2}$. For positive definite matrices $\|X^lY^l\|\le1$ implies $X^{2l}\preceq Y^{-2l}$ and hence $X^2\preceq Y^{-2}$. The last implication uses order preservation of the power $1/l$, immediate for $l=1$ and otherwise by the positive integral of $A(A+sI)^{-1}s^{1/l-1}$ up to a constant. By scaling, $\|XY\|^l\le\|X^lY^l\|$. Apply this to every exterior power to compare the initial partial sums of the decreasing log singular values of $(XY)$ multiplied by $2l$ with those of $X^lY^l$ multiplied by two. This compares the sums of exponentials since $\sum_i(a_i-t)_+$ is the maximum over initial partial sums less the count times $t$, and integration against $e^t dt$ gives $\sum_i e^{a_i}$. This yields the stated power trace inequality, including singular matrices by continuity.

Each diagonal $(C^l)_{pp}$ is $\operatorname{Tr}(C^l)/(6V)\le(2V)^{-1}\sum_k g(S(k))^l$. Under the uniform momentum measure the four $\sin^2(k_i/2)$ are independent in $[0,1]$ with mean $1/2$. The function $s\mapsto-\log(1-t g(s))$ is convex. Applying the chord inequality one coordinate at a time bounds its mean by the binomial mean used in $L_g$. This proves (5).

## 4. Joint thresholds

Call a site bad if one of its six based faces costs more than $\delta$ or if the sum over the 24 incident faces of $d_p\mathbf1_{d_p\le\delta}$ exceeds $E$. The actual nonnegative prices may also be any $\widetilde d_p\le |F_p|^2/2$, using those actual prices in **both** tests. For example this domination holds for the quaternion Wilson price with $F_p$ the Lie algebra logarithm in angle units. Hypothesis (4) must then hold for that vector.

Assign one of the two reasons to every site of $\Gamma$, specifying the face in the first case. As in [the simultaneous site estimate](WILSON_RG_EXIT_AUDIT.md), the $m_1$ assigned high faces form a set $H$ of distinct faces. On $H^c$ put $w_p$ equal to one fourth the number of the $m_0$ assigned sum sites incident to $p$. Thus $0\le w_p\le1$ and $\sum w_p\le6m_0$. The high faces contribute zero to the truncated sums. On the assigned event the quadratic prices therefore satisfy
$$
 \sum_{p\in H}d_p\ge m_1\delta,\qquad
 \sum_{p\notin H}w_p d_p\ge m_0 E/4 .
$$
Use $t_1$ on $H$, $w_p t_0$ elsewhere, and $L_g(wt)\le w L_g(t)$. Markov's inequality, (5) and the sum over assignments give
$$
 \Pr(\text{all sites of }\Gamma\text{ bad})\le q^{|\Gamma|},\quad
 q=6e^{L_g(t_1)-cb\delta t_1}
        + e^{6 L_g(t_0)-cb E t_0/4}.                                  \tag{6}
$$

The table gives sufficient integer $b$ for $q<0.0228$ under (4). “All” includes depth zero. “Later” starts at depth one. The $18$ all-depth column covers every $\alpha\ge18$, including the exact constraint.

| $E$ | $\delta$ | $c$ | Exact later | $18$ later | $18$ all | $16$ all | $4$ all |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 0.72 | 0.085 | 1 | 73 | 84 | 97 | 102 | 327 |
| 0.72 | 0.085 | 1/2 | 145 | 167 | 193 | 204 | 654 |
| 0.47 | 0.058 | 1 | 107 | 123 | 142 | 150 | 480 |
| 0.47 | 0.058 | 1/2 | 213 | 245 | 283 | 300 | 959 |
| 0.001706 | 0.0002046 | 1/2 | 60142 | 69267 | 79953 | 84666 | 271632 |
| 0.000663 | 0.00007952 | 1/2 | 154741 | 178219 | 205714 | 217841 | 698893 |

For example at $E=0.72,\delta=0.085,c=1/2$ the all-depth $18$ profile at $193$ uses $t_1=0.908564462054$ and $t_0=0.740932642487$. It gives $q\le0.022051091335$. At $\alpha=4$, $b=654$ the choices $0.231580820398,0.224415811449$ give $q\le0.022724927634$. These are sufficient coefficients in a quadratic concentration test. They do not give a range where a nonlinear gauge slice is convex.

The verifier chooses $t$ by comparing the rational derivative $L_g'(t)$ with the target $x=cb\delta$ or $cb E/24$. It uses the value of $L_g(t)-xt$ as an upper bound on its infimum and its supporting line at that $t$ as a lower bound. At the preceding integer $b$ the lower bound on the best expression (6) exceeds $0.0228$ in every row. This checks the rounding for the stated profiles only.

### A stability version of the hypothesis

Let $F$ be centered under a law with log-Sobolev constant $1/(cb)$ in Euclidean coordinates. Suppose its Jacobian in those coordinates is $J+R$ with $JJ^*\preceq C\otimes I_3$ and $\|R\|\le\eta$ throughout the allowed domain. For any fixed $a>0$, (4) holds with covariance majorant
$$
 ((1+a) C+(1+a^{-1})\eta^2 I)\otimes I_3 .
$$
Indeed the squared gradient of a linear observable is bounded by that quadratic form by Young's inequality. The exponential argument in §3 applies. With $e=(1+a^{-1})\eta^2$ the modified $L_g(t)$ in (5)–(6) is
$$
  L_{(1+a)g+e}(t)-\tfrac34\log(1-et),
$$
because the three zero modes at each nonzero momentum now have upper eigenvalue $e$. This allows a quantified derivative error without imposing linearity of the observable. Proving such estimates on the full effective action and controlling the excised large fields remain separate problems.

## 5. Reproduction and scope

~~~sh
work=$(mktemp -d)
python3 -B scripts/wilson_sym27_soft.py --bits 160 > "$work/160"
python3 -B scripts/wilson_sym27_soft.py --bits 256 > "$work/256"
cmp "$work/160" data/wilson_sym27_soft.json
cmp "$work/256" data/wilson_sym27_soft.json
python3 -B scripts/wilson_sym27_soft_check.py
~~~

The two interval replays agree byte for byte. The separate check builds the 64-link Bloch matrices from [Route D's path list](mass_gap_swarm_20261221/route_d_rg_bridge/verify_wave12_parametrix_rg.py#L75). It computes $\alpha I-\alpha^2 P(d^*d+D_g^*D_g+\alpha P^*P)^{-1}P^*$, removes the coarse gradient and compares its inverse with (1) for 115 momenta and three penalties. The maximum observed relative error was below $3.2\cdot10^{-15}$. It also checks that the zero-momentum pinned Hessian is positive with zero output precision. This numerical comparison checks conventions. The polynomial inequalities above are independent of its floating-point results.
