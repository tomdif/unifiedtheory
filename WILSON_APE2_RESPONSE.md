# From the APE2 minimum to the actual pinned integral

24 December 2026 AST · Proof for review · [Global estimate](WILSON_APE2_GLOBAL.md) · [Linear upper bound](WILSON_APE2_FLIP.md) · [Linear lower bound](scripts/wilson_ape2_response.py) · [Record](data/wilson_ape2_response.json)

## 1. Uniform conclusions

Use the lattice, map, target and period conditions of the global estimate. Set
$$
 \Phi(V)=-\log\int\exp\left[-b E-b\alpha\sum_f(1-\Re(V_f^{-1}B_f))\right]dU .
$$
The pin normalizer cancels in the quantities below. Write $V^+$ for all positive targets and $V^-$ for one negative link $e$. Fix $0<\alpha\le161/40$. On a fine forest slice as in §2, work in one color and put
$$
 H=D^*D+\alpha P^*P,\qquad u=P_e^*,\qquad p=\alpha u^*H^{-1}u .
$$
Here $D$ is fine curl and $P$ is the linearization of the seven-path map. Thus $p$ is dimensionless and depends on the periods. As $b\to\infty$,
$$
 \begin{aligned}
 \Phi(V^-)-\Phi(V^+)&=2b\alpha+\tfrac32\log(1-2p)+O(1/b),\\
 \operatorname{Hess}_{ee}\Phi(V^+)&=b\alpha(1-p)I+O(1),\\
 \operatorname{Hess}_{ee}\Phi(V^-)&=-b\alpha\frac{1-p}{1-2p} I+O(1).
 \end{aligned}                                                     \tag{1}
$$
All three error constants are **uniform in the periods**. They can depend on $\alpha$. The proof needs no bound on the total volume times the error probability of one large field.

For $\alpha=4$ the rational bounds are
$$
   0.448031292\ \le p\le 0.47770304255 .
$$
Thus the coefficient of $-b I$ at the flipped target is strictly greater than 21. In particular a coarse row contraction of the type in the [score test](WILSON_SCORE_WARD.md) cannot be uniform out to arbitrarily large $b$ at this penalty. The unspecified error gives no numerical onset for that conclusion.

## 2. Local gauge fixing and a positive comparison

In each cell $2z+\{0,1\}^4$, fix a tree rooted at $2z$ using only internal edges. Set its edges to identity. Gauge rotations fixed at the retained sites preserve the action. Successive Haar changes leave product probability Haar on the remaining edges. At polar zeros use the straight path. The zero sets are null since the squared norms are real analytic and nonzero at identity.

Index the remaining link variables by $i$, put $q_i=|U_i-1|^2$, and for $0\le t\le2$ define
$$
             A_t=E+\alpha\sum_f(1-\Re B_f)-t\alpha(1-\Re B_e).
$$
The flipped action is $2\alpha+A_2$. Group the priced terms of the local estimate with the $e$ term and keep other terms individually. This expresses $A_t$ as a sum of bounded-range nonnegative potentials $\psi_R$. Each bounds its positive-reference terms below by a factor $1/2001$ by (2) of the global estimate. Assign the union of the original supports even when a coefficient cancels.

For any set $I$ of free links and the set $\partial I$ of outside links within a fixed finite range,
$$
  c \sum_{i\in I} q_i\ \le\
     \sum_{R:R\cap I\ne\varnothing}\psi_R
  \ \le\ C \sum_{i\in I\cup\partial I} q_i .                       \tag{2}
$$
For the upper bound use the product chord inequality and $|B-1|\le2|M-1|$. For the lower bound reconstruct a free link by following the tree from its cell root, crossing that link and returning to the arrival root. The tree links equal identity. Within a cell this path contracts by finitely many square moves. Across cells it reduces to a straight double between adjacent retained sites. One may sort the steps on the cover and cancel backtracks. The double differs from its $B_f$ by at most twice the weighted sum of the two-square strip costs in chord. Squaring and summing gives a local bound by nearby positive terms, with bounded overlap. Enlarge the assigned support of each potential by a fixed collar containing all links it can help reconstruct. This guarantees the indicated incidence in (2). Terms independent of the conditioned variables can be included on both sides of a conditional density.

Near the identity (2) gives uniform positive lower and finite upper bounds on the eigenvalues of the slice Hessian. On each color it is
$$
                  H_t=H-t\alpha u u^* .
$$
Also $H_2\succeq H/2001$ by the global estimate, so $1-2p\ge1/2001$. The matrix $H_t$ has fixed finite range. The Neumann expansion of $H_t^{-1}$ using $I-H_t/C_0$ for a common upper spectral bound $C_0$ gives entries bounded by $Ce^{-c\,{\rm dist}(i,j)}$. The absolute row sums are uniformly bounded since balls grow at most polynomially.

## 3. Local tails without a volume factor

Use the Gibbs expectation for $bA_t$, $b\ge1$. Write $S_I=b\sum_{i\in I}q_i$. By (2),
$$
       \mathbb E[\exp(a S_I)\mid U_{\bar I}]
                \le C_1^{|I|}\exp(C_2 S_{\partial I}),             \tag{3}
$$
where $a=c/2$. For the numerator integrate the upper Gaussian envelope. For the denominator integrate the lower Gaussian envelope. Each single-link integral with fixed positive coefficient lies between positive constants times $b^{-3/2}$, from the angle density proportional to $\sin^2\theta$ and $q_i=2(1-\cos\theta)$. Thus the powers cancel.

Fix $i$. Use balls $I_j$ about it, $I_0=\{i\}$, increasing by a radius sufficient to include the previous boundary, ending at the whole graph at $J$. Then $|I_j|\le C_3(1+j)^4$. Choose $0<\rho<1$ with $a\rho\ge C_2(1-\rho)$. Use weights $\omega_j=(1-\rho)\rho^j$ for $j<J$ and $\omega_J=\rho^J$. Every coefficient in
$$
     \sum_{j=0}^J\omega_j(a S_{I_j}-C_2 S_{\partial I_j})
$$
is nonnegative. A link entering at step $k\ge1$ can be charged negatively only at $k-1$ and receives positive weight $a\rho^k$. The central coefficient is $a$. Hölder's inequality on the unconditional version of (3) gives
$$
    \sup_{i,t,\mathrm{periods},b\ge1}
                   \mathbb E\exp(a b q_i)<\infty .               \tag{4}
$$
The logarithm of the bound is at most $\log C_1$ times $C_3\sum_{j\ge0}(1+j)^4\rho^j$. This allows an extensive number of distant excursions.


## 4. Gaussian covariance by local integration by parts

Set $X_i=\sqrt b\log U_i$ in angular coordinates, using the principal logarithm on the full-measure chart. By (4) every fixed product of components has a uniform absolute moment bound of every fixed order, even at widely separated sites. Put $\delta=b^{-1/2}$ and use scalar indices including color in this section. For any monomial $F$ of fixed degree in these components,
$$
 \sum_j(H_t\otimes I_3)_{ij}\,\mathbb E[X_j F]
   =\mathbb E[\partial_i F]-\delta\mathbb E[N_i(X)F]+O_F(\delta^2), \tag{5}
$$
where $N_i$ is the derivative of the homogeneous cubic term of the action, with bounded coefficients and fixed local support. The error is uniform over positions at that degree.

To prove (5) insert a cutoff equal to one near identity on the variables on which the terms involving $i$ depend. Choose its larger support so all those polar means are bounded away from zero and the charts regular. The number of variables is bounded. Integrate by parts in $X_i$ only. All other factors in the density are independent of this differentiation. Within the cutoff the derivative of $b A_t$ is the indicated linear term plus $\delta N_i$ with remainder $O(\delta^2\sum_{\rm local}|X_j|^3)$. The derivative of the log Haar Jacobian is $O(\delta^2 |X_i|)$ since the Jacobian is smooth and even. Derivatives of the cutoff and removal of the cutoff in polynomial moments cost $O_F(e^{-c' b})$ by (4) and Cauchy. No differentiation at a polar zero is needed.

Multiply (5) by the inverse Hessian, using its absolute row bound. For $F=1$ the first moments are $O(\delta)$. For degree two the derivative term consists of first moments, so every third moment is $O(\delta)$. Returning with degree one gives
$$
       \mathbb E X_i X_j=(H_t^{-1}\otimes I_3)_{ij}+O(1/b).
$$
Taylor expansion of $\Im B_e$ begins with $\delta P_e X$ followed by a homogeneous quadratic at order $\delta^2$. The cubic expectation in its square gains the extra $\delta$. Similarly $1-\Re B_e$ begins with half the squared norm of the linear term. Thus with $R_t=u^*H_t^{-1}u$,
$$
 b\mathbb E(1-\Re B_e)=\tfrac32 R_t+O(1/b),\qquad
 b\mathbb E[(\Im B_e)(\Im B_e)^*] =R_t I_3+O(1/b).                \tag{6}
$$
The vector mean vanishes by simultaneous conjugation. The same cutoff argument controls the Taylor errors.

## 5. Integrating the reversed pin

The rank-one inverse gives $\alpha R_t=p/(1-tp)$. The derivative of $-\log\int e^{-bA_t}$ is $-b\alpha\mathbb E(1-\Re B_e)$. Integrate (6) from zero to two, then add $2b\alpha$. This proves the first line of (1). In a unit tangent direction $\xi$ the two diagonal Hessians of the actual target potential have quadratic forms
$$
 \pm b\alpha\,\mathbb E\Re B_e
       -b^2\alpha^2\mathbb E\langle \xi,\Im B_e\rangle^2 ,
$$
using respectively $t=0,2$. Substitution of (6) proves the remaining lines. All steps apply to fixed $\alpha$ in the stated range and uniformly to compact positive subintervals.

For the upper bound on $p$ at penalty four use $2p\le0.9554060851$ from the [integer dual](WILSON_APE2_FLIP.md#4-local-stability-on-every-rectangular-torus). For the lower bound take the trial one-form $A$ in [the new replay](scripts/wilson_ape2_response.py). The variational formula gives
$$
             p\ge\frac{4(PA)_e^2}{\|D A\|^2+4\|PA\|^2}.
$$
The trial need not be sliced since putting it into the forest adds a gradient zero at all retained sites, leaving $P A$ and $D A$ unchanged. The 22 coefficients specify 850 edges. The program computes $D A$ and $10P A$ by integer stencils and adds coincident entries before squaring. Widths $(3,5,5,5)$ and $(2,3,3,3)$ respectively reduce the check to 24 choices. Run the following from the repository root.

~~~sh
python3 -B scripts/wilson_ape2_response.py
~~~

This validates the listed rational endpoint independently of the asymptotic proof.

The [finite algebra checks](UnifiedTheory/Audit/WilsonApeGlobal.lean) include the collar weight comparison and the slope bound. The analytic estimates, including (6), are paper arguments for review.
