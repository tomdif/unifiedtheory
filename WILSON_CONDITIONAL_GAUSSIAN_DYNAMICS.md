# Ornstein–Uhlenbeck comparison for the actual conditional heat

28 December 2026 (New York) · Proof for review · [Weak equations](WILSON_MODE_GENERATOR_RESIDUAL.md) · [First rate](WILSON_SHARP_CONDITIONAL_RATE.md)

## 1. Semigroup estimate uniform in time

At a fixed good exterior, take the vector $f$ of [a fixed number of smooth Wilson modes](WILSON_CONDITIONAL_SLOW_READINGS.md), $m^2\lambda_i=r_i\le K$, and use $P_t=e^{-t\mathfrak L}$, $\mathfrak L=(m^2/b)L_F$. Let $Q_t$ be the independent Gaussian dynamics on the mode list,
$$
   (Q_t\varphi)(x)=\mathbb E\varphi\big(
           (e^{-r_i t}x_i+\sqrt{1-e^{-2r_i t}}\,G_i)_i\big),
            \qquad G\sim\gamma_k .
$$
Use $D(\varphi)=\|\nabla\varphi\|_\infty+\|\nabla^2\varphi\|_\infty$. For real $C^2$ functions with this bound finite,
$$
  \boxed{\displaystyle
     \sup_{t\ge0}\|P_t(\varphi(f))-(Q_t\varphi)(f)\|_{L^1_F}
                 \le C_{K,k} B^{-1/1000}D(\varphi).}                  \tag{1}
$$
The initial configuration in the $L^1$ norm has the actual conditional equilibrium law. This compares transition expectations on a specified list of readings without assuming that this list by itself is a Markov process.

The positive generator of $Q$ is $\mathcal N=\sum_i r_i(x_i\partial_i-\partial_i^2)$ by the Gaussian formula. If $\varphi_\tau=Q_\tau\varphi$, then
$$
             D(\varphi_\tau)\le e^{-r_{\min}\tau}D(\varphi),
               \qquad r_{\min}=\min_i r_i\ge c>0
$$
by differentiation in the displayed expression. First take smooth test functions, then approximate by Euclidean mollification preserving the derivative bounds.

## 2. Proof

For smooth bounded $g$ on the fiber, $|g|\le1$, differentiate in $s$ the pairing
$$
       \mathbb E_F[(P_s g)\,\varphi_{t-s}(f)],\qquad 0<s<t .
$$
By self-adjointness its derivative equals the pairing of $P_s g$ with $(\mathcal N\varphi_{t-s})(f)-\mathfrak L(\varphi_{t-s}(f))$. For any smooth $\psi$,
$$
   \mathfrak L(\psi(f))-(\mathcal N\psi)(f)
       =\sum_i(\mathfrak L f_i-r_i f_i)\partial_i\psi(f)
        -\sum_{i,j}(\Gamma(f_i,f_j)-r_i{\bf1}_{i=j})\partial_{ij}\psi(f).
$$
This is the diffusion chain rule with the positive generator convention. Use [the weak estimate (1)](WILSON_MODE_GENERATOR_RESIDUAL.md#1-result) with test $(P_s g)\partial_i\psi(f)$. Its supremum is at most $D(\psi)$ and its square root energy is at most $C_{K,k} D(\psi)(1+s^{-1/2})$ by the product rule, the spectral bound on $P_sg$ and [the gradient estimates](WILSON_CONDITIONAL_SLOW_READINGS.md#2-variances-distributions-and-gradients). The second sum costs at most $C_{K,k}B^{-1/125}D(\psi)$ in the pairing.

Consequently with $\psi=\varphi_{t-s}$ the integral of the absolute derivative is at most
$$
         C_{K,k} B^{-1/1000}D(\varphi)
                 \int_0^t e^{-c(t-s)}(1+s^{-1/2})\,ds .
$$
The integral is uniformly bounded, by splitting at $s=1$. Take both endpoints by continuity and use duality over $|g|\le1$. Smooth bounded readings suffice by density with the same bound, or by applying the conditional heat for a further vanishing time to a bounded test. At each finite volume $f$ is bounded, and mollification in $\varphi$ passes to the limit by its linear growth and finite Gaussian moments. This proves (1).

## 3. Correlations of the modes themselves

For every pair of selected readings, uniformly in $t\ge0$,
$$
         \mathbb E_F[f_j P_t f_i]=
                       {\bf1}_{i=j} e^{-r_i t}+O_{K,k}(B^{-1/1000}).
                                                                         \tag{2}
$$
Indeed if the left side is $c_{ji}(t)$, then $|c_{ji}'+r_i c_{ji}|\le C_{K,k}B^{-1/1000}$ by the weak estimate with $g=P_t f_j$. Its energy is at most the initial energy, bounded by the gradient estimates, and its supremum is polynomial in $B$, allowed in the arbitrary-power error. Integrate with $r_i\ge c>0$ and use the initial second-moment estimates. In particular $\|P_t f_i-e^{-r_i t}f_i\|_{L^2_F}^2\le C_K B^{-1/1000}$ by expansion at $t,2t$.

These statements concern the configuration diffusion evolving only the free links. The lattice field's four Euclidean coordinate axes are spatial arguments of the modes in these formulas. None of them is the additional diffusion time $t$.

