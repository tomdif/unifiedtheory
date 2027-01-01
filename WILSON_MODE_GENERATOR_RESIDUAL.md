# Weak generator equations for conditional Wilson modes

28 December 2026 (New York) · Proof for review · [Integration by parts](WILSON_CONDITIONAL_STEIN_IDENTITY.md) · [Dynamics](WILSON_CONDITIONAL_GAUSSIAN_DYNAMICS.md)

## 1. Result

Use the free box and [smooth readings $f_i$](WILSON_CONDITIONAL_SLOW_READINGS.md), the scaled generator $\mathfrak L=(m^2/b)L_F$, the gradient pairing $\Gamma$, and $r_i=m^2\lambda_i\le K$. At every good exterior and for every smooth free-fiber reading $g$, define $\mathcal E(g)=\mathbb E_F\Gamma(g,g)$. Then
$$
 \boxed{\displaystyle
      |\mathbb E_F[(\mathfrak L f_i-r_i f_i)g]|
         \le C_K B^{-1/1000}\sqrt{\mathcal E(g)}
                                    +O(B^{-\infty})\|g\|_\infty .}    \tag{1}
$$
This is a weak approximation. There is no bound here on the untested $L^2$ norm of the generator residual.

By the isometric action of interior gauges and invariance of the conditional law, $\mathfrak L$ preserves interior gauge invariance. Therefore the pairing on the left is unchanged on averaging $g$ under those gauges. Jensen gives no increase in either of the norms on the right. We may hence suppose $g$ invariant at the interior sites.

## 2. Return to the link metric

On the section write $v_g$ for its gradient in the initial velocity frames of the section representative, taking into account the fixed exterior frame transformation. Since this transformation and the interior gauge action are isometries and we are varying only free coordinates, the gradient norm is preserved. For $d g_Y$ the gradient with respect to the ordinary log section,
$$
              d g_Y=h P \mathcal L(hX)^* v_g,\qquad
          \|d g_Y-h P v_g\|\le C h^2 M\|v_g\|.
$$
Here $P$ projects onto $\mathcal H$ and $\mathcal L$ is [the exponential differential](WILSON_RELATIVE_COULOMB_SLICE.md#3-gauge-jacobian). Thus $m e_g\le\sqrt{\mathcal E(g)}$ in [the conditional identity (1)](WILSON_CONDITIONAL_STEIN_IDENTITY.md#1-statement). Pairing that identity with the unit eigenvector $a_i$ and using the negligible cutoff errors from [the reading estimate (1)](WILSON_CONDITIONAL_SLOW_READINGS.md#2-variances-distributions-and-gradients) gives
$$
     r_i\mathbb E_F f_i g
       =m^2\sqrt{\lambda_i}\,h\,
              \mathbb E_F[{\bf1}_{\mathscr A}\langle a_i,v_g\rangle]+e ,
       \quad |e|\le C_K B^{-1/1000}\sqrt{\mathcal E(g)}
                                      +O(B^{-\infty})\|g\|_\infty .
$$
In this step $r_i/\sqrt{\lambda_i}=m^2\sqrt{\lambda_i}$ and $h M=O(B^{-1/1000})$.

On the other hand the actual gradient in the representative frames is $B\sqrt{\lambda_i}(a_i+e_i)$ when the cutoff is unchanged, with $\|e_i\|\le C_K B^{-1/125}$ by [the differential comparison](WILSON_RELATIVE_GAUGE_RESPONSE.md#2-low-direction-estimate). Its polynomial bound elsewhere and the arbitrarily high power of the failure probability allow the use of Cauchy against $v_g$. Hence
$$
   \mathbb E_F[(\mathfrak L f_i)g]=\mathbb E_F\Gamma(f_i,g)
      =m^2\sqrt{\lambda_i}\,h\,
           \mathbb E_F[{\bf1}_{\mathscr A}\langle a_i,v_g\rangle]
                         +O_K(B^{-1/125})\sqrt{\mathcal E(g)} .
$$
Subtract the preceding equation to get (1).

For example for any bounded $|g|\le1$ one can use the conditional heat $e^{-t\mathfrak L}g$ for $t>0$. It is smooth with the same bound and $\mathcal E(e^{-t\mathfrak L}g)\le(2e t)^{-1}$ by the spectral theorem, with $e$ here Euler's number. The resulting time singularity in (1) is integrable at zero. This permits a comparison of the actual diffusions on these modes.

