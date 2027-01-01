# Integrating the cubic Wilson term with a fourth-order error

Research argument for review, 24 December 2026 · [Chart and localization](WILSON_THERMAL_CHART.md) · [Pressure and thermal consequence](WILSON_THERMAL_HALF.md)

The log of the Gaussian integral below can be of order $W/b$ even on a cell of diameter $o(\sqrt b)$. Taylor expansion of the exponential in that parameter would lose the estimate. We change the Gaussian variables to eliminate the first-order perturbation, then control the cost of the remaining change in law by entropy. The proof uses two different estimates for a derivative, a small uniform operator norm after scaling and an estimate in Gaussian mean square before scaling.

## 1. Conventions and statement

Write $\epsilon=b^{-1/2}$ and $\ell=\log(2+b)$. A tilde on $O$ or $\lesssim$ permits fixed powers of $\ell$. We work on a periodic four-dimensional grid of $W=\prod n_i\le b^{20}$ sites. Use
$$
 r/\ell^4\le \min_i n_i,\qquad b^\eta\le r\le\sqrt b/\ell^K
$$
for a fixed $\eta>0$. $K$ is sufficiently large after fixing the logarithmic powers in the input tube. All log exponents in the estimates can be taken independently of $K$. At momenta $p_i=2\pi j_i/n_i$ in $[-\pi,\pi)$ put
$$
 d_i(p)=e^{ip_i}-1,\quad \Lambda=d^*d,\quad
 \mathcal H=\{p: |p|_\infty\ge 1/r\},\qquad
 P(p)=\mathbf 1_{\mathcal H}\,(I-dd^*/\Lambda)/\Lambda .
$$
Use zero on the excluded modes. Norms of fields without a subscript are Euclidean, with sums over sites. Fourier transforms are unitary. There are three independent real colors. Let $A$ be the positive square root of $P$ on the transverse high subspace followed by inclusion into link fields. $X$ is a standard real Gaussian in this subspace of dimension $9|\mathcal H|$. Thus $Y=AX$ has covariance $P$. Translation and lattice reflections act orthogonally on the Gaussian coordinates.

Let $a$ be a constant link field given by four imaginary quaternions and $z=a+Ax$. With the signed boundary entries in plaquette order define
$$
 S_j(z)=[t^j]\sum_p\left(1-\operatorname{Re}
                  \prod_{e\in\partial p}\exp(t z_e^{\rm signed})\right).
$$
Here $p$ in a boundary sum denotes a face. Use each unoriented face once. Then $S_2=\|Dz\|^2/2=\|x\|^2/2$ with $D$ the ordinary curl, and
$$
 S_3=\sum_p (Dz)_p\cdot\sum_{\alpha<\beta}
                       z_\alpha^{\rm signed}\times z_\beta^{\rm signed}.
$$
Indeed the imaginary part of a face starts with these two coefficients and $1-\operatorname{Re}U=|\operatorname{Im}U|^2/(1+\operatorname{Re}U)$ near identity. Write $J_2,J_3$ for the degree two and three log volume corrections of [the chart, §1](WILSON_THERMAL_CHART.md). The properties used here are

* translation and coordinate reflection invariance, including reversal of incident oriented links
* a symmetric quadratic operator of norm $\widetilde O(1)$ for $J_2$
* $|J_3|=\widetilde O(W)$ and $\|\nabla_z J_3\|=\widetilde O(\sqrt W)$ on any fixed polylogarithmic sup tube.

Define
$$
 f=-S_3(z),\qquad g=J_2(z)-S_4(z),\qquad h=J_3(z)-S_5(z).
$$
For $|a|\le\ell^C$ and $B$ a sufficiently large fixed power of $\ell$, put $\mathcal T=\{x:\|Ax\|_\infty\le B\}$. In this notation $|a|$ uses just the 12 entries of the constant. The assertion is
$$
 \boxed{\displaystyle
 \log {\bf E}\big[{\bf1}_{\mathcal T}(X)
             e^{\epsilon f(X)+\epsilon^2 g(X)+\epsilon^3 h(X)}\big]
   =\epsilon^2{\bf E}\big[g(X)+f(X)^2/2\big]
                +\widetilde O(\epsilon^4 W).}                 \tag{1}
$$
The expectations at right are unrestricted. A uniform $\widetilde O(\epsilon^4 W)$ error in the exponent on the tube is permitted. No assumption about an expansion of the infinite-volume free energy is made.

## 2. The change of variables

In $x$, $f=f_3+f_2$ is a homogeneous cubic plus a homogeneous quadratic linear in $a$. The term pairing $DY$ with a constant vanishes by periodicity. Every monomial uses distinct colors of the varying field, hence each $f_i$ is harmonic. Take
$$
 u=\nabla f_3/3+\nabla f_2/2,\qquad B_x=\nabla u(x).
$$
Then $x\cdot u=f$, $B_x$ is symmetric and $\operatorname{tr} B_x=0$. Integration by parts gives
$$
 {\bf E}\nabla f\cdot u={\bf E}f^2
       ={\bf E}(\|u\|^2+\operatorname{tr} B_X^2).                \tag{2}
$$
For the second equality differentiate $x\cdot u$, then integrate the $x$ in $x\cdot B_x u$ by parts, using $\nabla\operatorname{div}u=0$.

Here and below write $w(p)=\mathbf1_{\mathcal H}/|p|$ with zero at zero, using torus distance. For $0\le j\le4$,
$$
 W^{-1}\sum_p w(p)^j\lesssim_{\sim}1,\qquad
 \sup w\le r .
$$
For positive powers sum dyadic shells using $\prod_i (n_i s+1)/W\le C\ell^{16}s^4$ at radii $s\ge1/r$. This proves the assertion also at the logarithmic endpoint. The symbol of $A$ is bounded by $Cw$. On the tube, or a fixed enlargement, we have
$$
 \begin{split}
 \|B_x\|_{\rm op}&\lesssim_{\sim} r,\qquad
   \|B_x\|_{S_j}^j\lesssim_{\sim} W\quad(j=2,4),\\
 \|B_x-B_y\|_{S_2}&\lesssim_{\sim}\|A(x-y)\| .                  \tag{3}
 \end{split}
$$
$S_j$ in a norm denotes a Schatten class. For the first line, differentiate the trilinear curl expression twice. When the curl is on the background, move its difference onto the two test fields by summation by parts and the discrete product rule. Shifts cost no norm. Each term is now a bounded local coefficient between a first difference of $A$ and $A$, in either order. The former is bounded on Euclidean space, the latter supplies the displayed Schatten estimates. This derivative count is important. For the second line leave differences as finite shifts. Each term has the form $A^* M A$, with shifts allowed, and a local multiplier whose Euclidean coefficient norm is at most $C\|A(x-y)\|$. In the square of its Hilbert–Schmidt norm the two kernels of $AA^*$ give an absolutely summable product of norm $\widetilde O(1)$ by Parseval and the fourth inverse power sum. Cauchy–Schwarz on translated coefficients proves (3).

## 3. Gaussian force estimates

Put $Z=Au(X)$ and
$$
 Q(x)=g(x)+(\|u(x)\|^2+\operatorname{tr}B_x^2)/2,\qquad
 R(x)=h(x)+\operatorname{tr}B_x^3/3 .
$$
We use the following bounds
$$
 \begin{split}
 {\bf E}\{\|u\|^2+\|Z\|^2+\|B_X u\|^2+\|\nabla Q(X)\|^2\}
       &\lesssim_{\sim} W,\\
 \|Y\|_\infty+\|Z\|_\infty &\lesssim_{\sim}1
       \quad\text{outside a set of probability }O_D(b^{-D})
       \text{ for every fixed }D.                               \tag{4}
 \end{split}
$$
We give the moment details since replacing the third term by a uniform operator bound would cost a power of the cell size.

In the following Fourier estimates convolution and averages over momenta use mass $1/W$ per point. Matrix and color multiplicities are bounded. Local multilinear terms in the fields, including shifts, have bounded vertices with the usual factor $W^{-(j-1)/2}$ for $j$ inputs. Write
$$
 u=A^*\{F(Y,Y)+L_a Y\}
$$
where $F$ is a local bilinear expression and $L_a$ is a translation invariant linear operator with symbol $O(|a||p|)$. The symbol bound follows from the curl on one of the varying fields of $f_2$. The field $F(Y,Y)$ has mean zero by the distinct colors. Its spectral covariance at each momentum is bounded by $C(w^2*w^2)(p)=\widetilde O(1)$ by Wick pairing and Cauchy–Schwarz. Hence $Z=P(F+L_aY)$ has covariance bounded by $\widetilde O(w^4)$, and $u$ by $\widetilde O(w^2)$. All site variances of $Y,Z$ are polylogarithmic. A centered quadratic Gaussian polynomial of variance $\sigma^2$ has tail $\le C\exp(-ct/\sigma)$ at $t\ge\sigma$, by diagonalizing and bounding the product of the centered square moment generating functions for argument $c/\sigma$. Adding linear terms and taking a union bound proves the second line of (4), with fixed log powers. Choose $B$ so that $\|Y\|_\infty,\|Z\|_\infty\le B/4$ on this event. All polynomial expressions below have at most polynomial moments in $b$ of each fixed order by $W\le b^{20}$ and the symbol bounds, so omitted expectations there are negligible to arbitrary order.

For $B_X u$ we must bound $A^* L_a Z$ and $A^* F(Y,Z)$, allowing either ordering. The first uses $\|A^* L_a\|_{\rm op}\lesssim_{\sim}1$. In the second, separate $Z$ into its first and second Gaussian chaoses. For the product with no internal contractions the variance per site after $A^*$ is bounded by a polylogarithm times
$$
 \frac1{W^2}\sum_{p,q}w(p+q)^2 w(p)^2 w(q)^4
         \lesssim_{\sim}1 .
$$
Indeed one can bound the squared norm of each symmetrized Gaussian tensor by the squared norm before symmetrizing times a factorial. The inner tensor for the second chaos has the additional bounded convolution $w^2*w^2$. The constant contraction is killed by $A^*$. For the contraction of $Y$ with one input of the quadratic part of $Z$, the one remaining $Y$ at momentum $k$ has a multiplier bounded before $A^*$ by
$$
 C W^{-1}\sum_q w(q)^2 w(k+q)^2\lesssim_{\sim}1 .
$$
Thus the variance after $A^*$ is bounded using the average of $w^4$. This proves the bound for $B_X u$.

The $x$ gradient of the trace-square part of $Q$ is $A^*$ applied to a translation invariant affine function of $Y$ with linear operator norm $\widetilde O(1)$ by (3). Its constant part vanishes after projection. The same is true for $J_2$. For the local cubic gradient of $S_4$ in field variables, the linear chaos has bounded coefficients up to logs by the site variance estimate. Higher chaoses have bounded spectral covariances up to logs by the same convolution bound and the average of $w^2$. The remaining gradient is $B_X u$. This proves (4).

## 4. Entropy upper bound

Use $y=F_\epsilon(x)=x-\epsilon u(x)$ on $\mathcal T$. The convex tube and (3) imply injectivity and invertibility of the derivative. Its eigenvalues differ from one by $o(1)$. Expansion of the inverse Jacobian through third order, with remainder at most $C\epsilon^4\|B_x\|_{S_4}^4$, transforms the integral to
$$
 \int_{F_\epsilon(\mathcal T)}
     \exp\{\epsilon^2 Q(x)+\epsilon^3 R(x)+\widetilde O(\epsilon^4 W)\}
                     \,d\gamma(y),\quad x=F_\epsilon^{-1}(y),     \tag{5}
$$
where $\gamma$ is standard Gaussian measure. Indeed $-\|x\|^2/2+\epsilon f(x)=-\|y\|^2/2+\epsilon^2\|u(x)\|^2/2$ exactly.

Discard the uniform remainder for the moment and normalize (5) to a probability $\nu$ in $y$. Its log integral equals the expectation of the exponent minus the relative entropy $D(\nu\Vert\gamma)$. Couple $y$ to a standard Gaussian $X$ so that
$$
                 {\bf E}\|y-X\|^2/2\le D(\nu\Vert\gamma).
$$
For completeness, in one dimension with smooth positive density the increasing quantile map $T$ from $\gamma$ gives entropy
$\mathbf E[(T-X)^2/2+T'-1-\log T']$ by integration by parts. This dominates the first term. Apply the one-dimensional construction to successive conditional distributions and add by the chain rule. To justify it here one can first smooth the bounded-support target by $y\mapsto\sqrt{1-\delta}\,y+\sqrt{\delta}\,G$ with independent standard $G$. Entropy decreases by conditional Jensen since this preserves $\gamma$. Each conditional law of the smoothed target is a mixture of equal-variance Gaussians with bounded means. Its quantile differs from $\sqrt\delta X$ by a bounded function, so the integrations by parts follow by truncation. Pass to a weakly convergent subsequence of couplings using tightness and lower semicontinuity of the quadratic cost.

Write $d_0=y-X$, $x_1=X+\epsilon u(X)$ and $s=x-x_1$. On the event of (4), $X,x_1,x$ belong to the tube. Taylor expansion of the quadratic vector $u$ gives
$$
 M=\|u(x_1)-u(X)\|
       \le\epsilon\|B_X u(X)\|+\widetilde O(\epsilon^2 r\sqrt W).
$$
The quadratic remainder applies $A^*$ to a local bilinear expression in $Z,Z$. Hence $\mathbf E[{\bf1}_{\rm good} M^2]\lesssim_{\sim}\epsilon^2 W$. From $s=d_0+\epsilon(u(x)-u(X))$ and (3),
$$
 \|s\|\le 2(\|d_0\|+\epsilon M),\quad
 \|u(x)-u(X)\|\le M+\widetilde O(r)\|s\|,\quad
 \|A(x-X)\|\le\epsilon\|Z\|+Cr\|s\| .                           \tag{6}
$$
For $Q$ we have the one-sided Taylor bound
$$
 Q(x)\le Q(X)+\nabla Q(X)\cdot(x-X)
       +\widetilde O(\|A(x-X)\|^2)+\tfrac12\|u(x)-u(X)\|^2 .       \tag{7}
$$
For $g$ this is the local quartic estimate and the quadratic operator bound. The trace square uses (3). For the squared vector norm, the Taylor remainder in the pairing with $u(X)$ is an inner product of $Z$ with a local bilinear expression in $A(x-X)$ and costs at most the displayed field error since $\|Z\|_\infty\le B$. Also
$$
 |R(x)-R(X)|\lesssim_{\sim}\sqrt W\,\|A(x-X)\| .                 \tag{8}
$$
The trace cube uses the $S_4,S_4,S_2$ product estimate from (3), and the local quintic and $J_3$ use their field gradients.

Combining (4), (6)–(8) gives
$$
 \begin{split}
 {\bf E}[\epsilon^2 Q(x)+\epsilon^3 R(x)]
 &\le \epsilon^2{\bf E} Q(X)
   +\epsilon^3{\bf E}[\nabla Q(X)\cdot u(X)+R(X)]\\
 &\hspace{6mm}+\tfrac12{\bf E}\|d_0\|^2+\widetilde O(\epsilon^4 W).
                                                                    \tag{9}
 \end{split}
$$
In detail the quadratic errors on the good event cost at most a log power times $\epsilon^4 W+\epsilon^2 r^2{\bf E}\|s\|^2$ after expectation. The linear errors in $\|s\|$ are bounded by
$\epsilon^2\|\nabla Q(X)\|\|s\|+\widetilde O(\epsilon^3 r\sqrt W)\|s\|$.
Young's inequality with a sufficiently small fixed coefficient of $\|s\|^2$ pays $\widetilde O(\epsilon^4 W)$ by (4) and $\epsilon r\le1$. Use (6) and $\epsilon^2 r^2$ times the fixed log powers tending to zero to obtain the stated cost. On the bad event $x$ is uniformly polynomially bounded since $Ax$ is in the tube and the smallest singular value of $A$ on its domain is bounded below. All neglected terms there are negligible by (4). No Gaussian tail of the tilted measure is required.

The coefficient of $\epsilon^3$ vanishes for **each fixed $a$**. Under simultaneous sign reversal of $a,X$ the polynomial in brackets is odd, since $u$ is even, $B_X$ odd and $Q$ even. Under geometric inversion of all four axes the conditional expectation at $a$ equals the expectation at $-a$. Indeed link inversion includes sign and shift, all face actions are preserved, the gradient operations are equivariant and the high cutoff is invariant. These two symmetries force zero. The entropy cancels the cost term of (9). This proves the upper inequality in (1) by (2).

## 5. Lower bound

Integrate on the image of the good event under $x=X+\epsilon u(X)$. This map too is injective on the original tube by (3). The image lies in the tube. The log density including the ordinary Jacobian, relative to standard Gaussian at $X$, is
$$
 \begin{split}
 &\epsilon^2\{g+\nabla f\cdot u-\|u\|^2/2-\operatorname{tr}B_X^2/2\}\\
 &\quad+\epsilon^3\{h+\nabla g\cdot u+
          \nabla^2 f[u,u]/2+\operatorname{tr} B_X^3/3\}
          +\widetilde O(\epsilon^4 W).
 \end{split}
$$
All functions are at $X$. The local remainders use $\|Z\|_\infty\le B$, the quadratic form bound for $J_2$, the gradient bound for $J_3$ and (3). The cubic coefficient again has zero full expectation by sign and geometric inversion. Jensen conditional on the good event costs a negligible log probability, and replacing the polynomial expectations by full expectations costs a negligible error. Equation (2) proves the other inequality. This completes the integral estimate.

