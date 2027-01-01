# Controls for the holomorphic lift and spatial curvature

27 December 2026 (New York) · [Operator construction](WILSON_SPECTRAL_LIFT.md) · [Spatial derivative argument](WILSON_SPATIAL_FISHER.md) · [Script](scripts/wilson_spectral_lift_checks.py) · [Record](data/wilson_spectral_lift_checks.json)

## 1. The Poisson comparison and the slope test

The program checks the Poisson secant for 825 rational pairs of arguments including negative displacements, both endpoints in the boundary variable and the zero displacement. For $|q|<1$, $-1\le y\le1$, the difference between the secant and the kernel is
$$
   \frac{1+q^2+2qy}{1-q^2}-\frac{1-q^2}{1+q^2-2qy}
        =\frac{4q^2(1-y^2)}{(1-q^2)(1+q^2-2qy)} .
$$

Test the following exact holomorphic operator families in the right half-plane,
$$
            G(x)=xB+C/x,\qquad M_\tau(x)=e^{-\tau G(x)} ,
$$
with positive definite real symmetric $B,C$ that do not commute. Since the Hermitian part of $G$ is positive on that half-plane, the exponential is a contraction there by differentiating the squared norm of its action at time $\tau$. On the real ray the ordered positive costs $g_i$ are the eigenvalues of $G$. At a simple eigenvalue with real normalized eigenvector $v_i$ the two supporting coefficients are
$$
 \alpha_i=x\langle v_i,Bv_i\rangle=(g_i+xg_i')/2,\qquad
 \beta_i=\langle v_i,Cv_i\rangle/x=(g_i-xg_i')/2 .
$$
This permits a check by closed-form eigenvalues of the two-by-two matrix without using the lift to compute a derivative. For 24 positive families, five centers, three clock parameters and four length ratios the script checks **1,440** supporting sums and **360** Hessian estimates, using second-order power series. The smallest ratio of lower sum to actual sum is between $.008369165$ and $.008369166$. The inequality can lose considerably at large displacements.

## 2. Avoided crossings

Set $B=\operatorname{diag}(1,2)$, $C$ of diagonal $2,1$ and off-diagonal $\epsilon$, and evaluate at $x=1$. The two costs are
$$
        g_\pm(x)=\tfrac32(x+1/x)
                   \ \pm\ \tfrac12\sqrt{(x-1/x)^2+4\epsilon^2/x^2}.
$$
In particular $g_+''(1)=3+2\epsilon+1/\epsilon$. A termwise upper bound by $g_+(1)-g_+'(1)=3+2\epsilon$ is false. The Gibbs average of $g-xg'-x^2g''$ at $x=1$, time one, is instead $\tanh(\epsilon)/\epsilon>0$. The program checks five values down to $10^{-16}$ including the signs of both divergent curvatures. The weighted estimate in [the proof](WILSON_SPATIAL_FISHER.md#3-first-and-second-derivatives) survives this test.

## 3. Countably many sheets

For a diagonal model on indices $n\ge2$ take $g_n(x)=(2+x+1/x)\log n$. The constant part of the cost uses equal fractions in the scalar Poisson comparison. More explicitly, at $x=1$ the supporting cost is $2(r+r^{-1})\log n$, which is at least $(2+r+r^{-1})\log n$ and exceeds it away from $r=1$. For $\Re x>0$ the real part of $2+x+1/x$ is greater than 2, so at every $\sigma\ge1$ the absolute sum is bounded by $\zeta(2)-1<1$. At $x=1$ the power $\tau=1/4$ diverges by the harmonic series. This gives genuine missing early traces with an explicit lift. The script checks the two endpoint zeta values. The infinite-series argument is analytic.

~~~sh
python3 -B scripts/wilson_spectral_lift_checks.py
~~~

The two precision runs at 192 and 288 bits agree on the reported floors times $10^9$. These calculations exercise the support and curvature conclusions. They do not formalize the boundary Hilbert space, analytic continuation or the underlying Wilson estimates.
