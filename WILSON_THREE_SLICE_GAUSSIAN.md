# The sharp three-slice threshold in the free field

30 December 2026 (New York) · Model proof and numerical checks · [Three-slice theorem](WILSON_THREE_SLICE_ENTROPY.md) · [Refining free field](WILSON_GAUSSIAN_CUT_MEMORY.md) · [Finite checks](scripts/wilson_three_slice_entropy.py)

## 1. What the static defect detects

Use the [free scalar with precision $\mu_P^2-d^2\Delta_{\rm ticks}$](WILSON_GAUSSIAN_CUT_MEMORY.md#2-one-sweep-and-the-pressure-bound) in the same geometry. With $n=P/a$ cuts, fix the first, $L$, and write $A,B$ for the next two. For one real spatial Fourier coordinate put $t=e^{-a\epsilon_d}$, where
$$
 \epsilon_d=2d\,\operatorname{arsinh}\left(
    \frac{\sqrt{\mu_P^2+4d^2\sum_{i=1}^3\sin^2(\pi k_i/(Pd))}}{2d}
                                        \right).
$$
The conditional law is the Gaussian chain from $L$ back to $L$ in $n$ steps with free one-step coefficient $t$ and innovation variance $1-t^2$. A deterministic translation given $L$ removes the conditional mean. For $1\le i\le j<n$ its conditional covariance is
$$
     t^{j-i}\frac{(1-t^{2i})(1-t^{2(n-j)})}{1-t^{2n}}.
$$
Indeed start at fixed $L$, write the steps as sums of independent innovations, and subtract the covariance through the last endpoint by one-variable regression. Thus the squared conditional correlation of $A,B$ is
$$
                w_n(t)=\frac{t^2}{1+t^2}
                               \frac{1-t^{2(n-2)}}{1-t^{2(n-1)}}. \tag{1}
$$
The spatial coordinates are conditionally independent pairs. In particular the limiting largest squared correlation at positive mass $\mu$ is
$$
             w=\frac{e^{-2a\mu}}{1+e^{-2a\mu}}<1/2 .
$$
The mesh limit precedes the volume limit. For fixed positive mass and fixed $P$, even the largest $w_n$ is strictly below $w$ through sufficiently fine refinement, by the finite-length factor and the uniform lower bound on $\epsilon_d$ from the zero spatial momentum. With $\mu_P=1/P$, the low-frequency values approach $1/2$ instead.

## 2. The optimal coefficients

For $\lambda+K>1$ the [defect](WILSON_THREE_SLICE_ENTROPY.md#1-a-static-inequality-with-a-spatial-error-allowance) of conditionally Gaussian pairs with deterministic covariance vanishes if and only if each squared canonical correlation $v$ satisfies
$$
                     K v\le\lambda(\lambda+K-1).                   \tag{2}
$$
Here $0<\lambda<1$, $K>0$. The equality case is allowed. A proof valid for arbitrary nonlinear messages follows in §3.

For fixed mass take
$$
     \lambda_e=1/2,\quad K_e=\frac1{2(1-2w)},\qquad
     w<\lambda_o<1/2,\quad K_o=\frac{\lambda_o(1-\lambda_o)}{\lambda_o-w}.
$$
Both satisfy (2). Thus at each fixed $P$ the defect is zero for sufficiently fine meshes. As $\lambda_o\downarrow w$ the factor in the half-step inequality approaches
$$
       1-\frac{1/2-w}{K_e}=4w(1-w)=\operatorname{sech}^2(a\mu).
$$
Consequently the mass expression $a^{-1}\operatorname{arcosh}(q^{-1/2})$ gives exactly $\mu$ in this limit. This checks the sharp exponent of the information recurrence against the independent [mode sum](WILSON_GAUSSIAN_CUT_MEMORY.md#1-what-the-test-measures). The Gaussian comparison does not invoke a Wilson reconstruction theorem for the scalar field.

These coefficients are optimal within this test. Equation (2) forces $\lambda_o\ge w$ and $K_e(\lambda_e-w)\ge\lambda_e(1-\lambda_e)$, so
$$
   1-q\le\frac{(1-w-\lambda_e)(\lambda_e-w)}
                   {\lambda_e(1-\lambda_e)}
        =1-\frac{w(1-w)}{\lambda_e(1-\lambda_e)}
        \le 1-4w(1-w).
$$

## 3. Gaussian entropy calculation

After subtracting conditional means and whitening, write the pair as two standard Gaussian linear images $P_1 Z,P_2 Z$ of a standard normal vector $Z$ in their combined dimension. Rows of each $P_i$ are orthonormal. Put $c_1=1/(\lambda+K)$ and $c_2=K/(\lambda+K)$. On each canonical two-plane the matrix condition
$$
                    c_1 P_1^\top P_1+c_2 P_2^\top P_2\le I         \tag{3}
$$
has determinant test $(1-c_1)(1-c_2)\ge c_1c_2 v$ for the difference from identity. Since $0<c_i<1$, this is equivalent to (2). To see it directly, take the unit rows $(1,0)$ and $(\sqrt v,\sqrt{1-v})$ and expand the two-by-two determinant. Different modes are orthogonal.

Here are details of the entropy implication. Let $f$ be a bounded probability density relative to standard Gaussian measure $\gamma$. Its projection to $P_i Z$ has density $f_i$ obtained by integrating along the orthogonal complement. Run the interpolation
$$
     f_t(z)=\int f(e^{-t}z+\sqrt{1-e^{-2t}}\,y)\,d\gamma(y).
$$
It commutes with the projections. Initially add a small positive constant and renormalize so that logarithms are bounded. For $t>0$ the derivative of the interpolation is $(\Delta-z\cdot\nabla) f_t$ by Gaussian integration by parts. Integration by parts once more gives
$$
   -\frac{d}{dt}\int f_t\log f_t\,d\gamma
                       =\int |\nabla f_t|^2/f_t\,d\gamma .
$$
The same identity holds for each projected density. Its gradient is the conditional mean of $P_i\nabla f_t$. By weighted Cauchy–Schwarz the projected integral on the right is at most $\int|P_i\nabla f_t|^2/f_t\,d\gamma$. Multiply by $c_i$ and add using (3). Integration from zero to infinity gives
$$
             \sum_i c_i\int f_i\log f_i\,d\gamma_i
                            \le\int f\log f\,d\gamma .              \tag{4}
$$
For the endpoints, continuous bounded functions are dense in Gaussian $L^1$, the interpolation is contractive there and converges on such functions by dominated convergence. The lower and upper bounds on the densities permit passing the entropy to the limit. Let the added constant tend to zero using continuity of $x\log x$ on bounded intervals.

For each fixed $L$, take $f$ to be the posterior density of $Z$ given a finite message. Each message value of positive probability gives a bounded density by Bayes. Average (4) over that message and $L$ to get (1) of the three-slice argument with zero error. If (3) fails, take a unit vector $u$ violating it. Use a binary signal with mean $\alpha g(Z)$ where $g$ is the centered truncation of $u\cdot Z$ to $[-R,R]$, $0<\alpha<1/(2R)$. The information of this signal about any observation $D$ is
$$
         \tfrac12\alpha^2\|\mathbb E[g\mid D]\|^2+O(\alpha^4 R^4)
$$
by expanding the binary entropy. Conditional expectations of the untruncated linear function on the two images have squared norms $|P_i u|^2$. Choose $R$ large using $L^2$ convergence and then $\alpha$ small. The weighted sum of the two projected informations now exceeds the full information. This proves necessity.

## 4. Failure at spatial order in the massless limit

If $\lambda_e+\lambda_o<1$, one parameter $\lambda$ is strictly below $1/2$. For that parameter the allowable $v$ in (2) is at most $\lambda<1/2$. With $\mu_P=1/P$, choose a fixed small momentum annulus $0<\eta_1\le|2\pi\mathbf k/P|\le\eta_2$. Choose $\eta_2$ so small that the limiting $t^2/(1+t^2)$ exceeds $\lambda$ by a fixed amount on the whole annulus. Since $\eta_1>0$, the finite-ring factor in (1) tends uniformly to one after refinement. At large $P$ there are at least $cP^3$ real coordinates with this violation.

A particularly simple witness in each such coordinate is the binary signal of §3 using the standardized $B$ coordinate itself. Given $L$ it depends only on $B$. Its defect is $I(V;A\mid L)-\lambda I(V;B\mid L)$, whose quadratic coefficient approaches $(v-\lambda)/2$ as the truncation grows. Truncation and amplitude can be fixed uniformly by the positive separation and the common Gaussian tail. Generate all these signals with independent coins. The conditional inputs are products and each coordinate is standardized given $L$, so the informations add. For that pair of parameters,
$$
        \liminf_{P\to\infty}\liminf_{d\to\infty}
             P^{-3}{\cal D}_{\lambda,K}(L,A,B)>0.                  \tag{5}
$$
The pressure is still bounded per spatial volume. This gives an explicit failure of the static hypothesis at its precise order in a massless limit.

## 5. Finite checks

The [data](data/wilson_three_slice_entropy.json) include direct inversions on 16 pinned Gaussian chains and 32 positive form tests. The periodic binary checks use 32 rings, including asymmetric point weights, with 160 half-steps and 800 triple comparisons. The checks even verify a zero-defect bound for some examples by the following finite inequality.

For each conditional binary pair given $L$, let $Z$ be the centered standardized input $A$. If $|\mathbb E[Z\mid B,L]|\le1/3$, the map $x+yZ\mapsto x+y\mathbb E[Z\mid B,L]$ contracts $L^2$ into $L^6$. Indeed with $r=1/3$ expand the sixth power. The linear term vanishes. Bound the two higher odd terms by the adjacent even powers using $2|uv|\le u^2+v^2$. The coefficients of $x^4y^2,x^2y^4,y^6$ are then bounded respectively by $15r^2+10r^3$, $10r^3+15r^4+3r^5$, $3r^5+r^6$, at most $3,3,1$. Hölder gives $\mathbb E[f(A)g(B)]\le\|f\|_2\|g\|_{6/5}$ in the conditional law. Taking $f,g$ to be posterior marginal density ratios to powers $1/2,5/6$ and applying the entropy variational inequality proves (4) with these coefficients. They correspond to $\lambda=1/3,K=5/3$. The sufficient test passed in 16 rings. For the others the script uses the general ceiling (7) of the [three-slice estimate](WILSON_THREE_SLICE_ENTROPY.md#2-the-exact-allowance-for-the-ends-of-the-ring). These are finite model checks only.
