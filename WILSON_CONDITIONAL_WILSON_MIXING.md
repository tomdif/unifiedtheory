# Low conditional Wilson rates down to zero for bounded readings

27 December 2026 (New York) · Proof for review · [Variance theorem](WILSON_CONDITIONAL_WILSON_VARIANCE.md) · [Guide](WILSON_CONDITIONAL_VARIANCE_GUIDE.md)

## 1. Exponential estimate with a uniform floor

Take the law, box and symmetry of [the variance theorem](WILSON_CONDITIONAL_WILSON_VARIANCE.md#1-result), $B=\sqrt b$, $B\le m\le B^{1+1/2000}$, all periods greater than $400m$. No initial smoothness is needed in this note. With $|f|\le1$ invariant at the interior vertices, let
$$
          L_F=-\Delta_{\mathrm{conf},F}+b\,\nabla_F S\cdot\nabla_F,
                \qquad S_t=e^{-tL_F}
$$
act on the free links at fixed exterior, where $S$ is the sum of the Wilson face prices. Write $\mathbb E_F$ for the conditional expectation given the exterior. The $L^2$ norm and spectral projections below use the full probability over exterior and free links. With a constant $C$ and every fixed $D>0$,
$$
    \boxed{\displaystyle
       \|S_t f-\mathbb E_F f\|_2^2\le
           e^{-2\lambda t}\|f-\mathbb E_F f\|_2^2+C_D B^{-D},
       \qquad
         \lambda=(1-C B^{-1/1000})\,3\pi^2 b/m^2,\quad t\ge0 .}        \tag{1}
$$
In the direct integral interpretation the spectral projection at zero is conditional expectation because each free product is connected and has smooth positive density. The conditional heat preserves boundedness and interior invariance and smooths in the free variables for $t>0$, as in [the heat construction §2](WILSON_CONDITIONAL_SPECTRAL_BAND.md#2-heat-gradients-with-no-input-moment-hypothesis). For $V(t)=\|S_t f-\mathbb E_F f\|_2^2$, spectral calculus and (1) of the variance theorem give
$$
     V'(t)=-2\mathbb E|\nabla_F S_t f|^2\le-2\lambda(V(t)-C_D B^{-D}).
$$
The differential inequality gives (1) by continuity at zero. It applies to all times, with no accumulation of the error as $t$ increases.

## 2. Spectral mass

For any fixed $0<\eta<3\pi^2$, and $\Pi$ the spectral resolution of $L_F$,
$$
     \boxed{\displaystyle
        \|\Pi_{(0,\,(3\pi^2-\eta)b/m^2]} f\|_2^2=O(B^{-\infty}).}    \tag{2}
$$
Indeed at $\ell=(3\pi^2-\eta)b/m^2$ the squared norm is at most $e^{2\ell t}V(t)$. For any desired power $a$, use $t=J(m^2/b)\log B$, where $\eta J>a+1$, and $B$ large enough that $\lambda-\ell\ge(\eta/2)b/m^2$. Choose $D>a+2(3\pi^2-\eta)J$. Then (1) bounds this expression by $O(B^{-a})$. In particular after time $(m^2/b)(\log B)^2$ the heat of any such reading differs from conditional equilibrium by $O(B^{-\infty})$ in $L^2$.

This removes the positive lower endpoint from [the previous conditional band](WILSON_CONDITIONAL_SPECTRAL_BAND.md#1-result-on-the-conditional-heat-spectrum), including the part that could have been invisible to an energy threshold. It also increases the upper range of box sizes. The spectral statement is about **weight for bounded tests**. Unit vectors in a low band may still be very concentrated, with arbitrarily small $L^1$ norm. The statement concerns a configuration-space heat generator with an unupdated exterior. It does not give a physical Hamiltonian mass gap.

