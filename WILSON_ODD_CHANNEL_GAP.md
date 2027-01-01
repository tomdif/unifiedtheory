# An odd-reflection gap from the rank of a single conditional channel

28 December 2026 · Proof for review · [Conditional law](WILSON_WALL_CONDITIONING.md) · [Rank estimate](WILSON_SKEW_RANK.md) · [Two time scales](WILSON_TWO_STAGE_EVEN_FOLD.md)

## 1. Finite-cutoff statement

Use the ordinary positive transfer $T$ in Perron units on a periodic spatial lattice with the two site reflection walls of the first link. Write $\Delta_+$ for the one-tick gap of $1-T$ in the neutral, zero-momentum space **even under the long-axis reflection** $R_y$ after removing one Perron vector. Both parities on the other axes are included. Let $\Delta_-$ be the gap in the neutral space **odd under $R_y$**, of zero longitudinal momentum and arbitrary transverse momenta. A vacuous gap is taken as one. For every positive integer $l$ and $0<\rho<1$,
$$
  \boxed{\displaystyle
      \Delta_-\ge
           \frac{(1-\rho^2)\mathcal R_\rho(l)}
                              {48(l+\Delta_+^{-1})} .}             \tag{1}
$$
Here $\mathcal R_\rho(l)$ is the bounded scalar in [the conditional law (3)](WILSON_WALL_CONDITIONING.md#2-singular-values-and-a-measurable-statistic), measured on one arm after fixing the two walls of a padded time interval. No singular values of the sharp-cut vacuum are needed.

To prove this, take an odd unit eigenvector at eigenvalue $\lambda>0$ in the tested sector, choosing a definite transverse momentum. Conjugate by the positive vacuum $\Psi$ to write it as $\Psi f$, with $\mathbb E_\pi|f|^2=1$ for the stationary cut law $\pi$. The entrywise absolute value $|f|$ is neutral, invariant under all three translations and even under $R_y$. The ordinary positive kernel and the variational estimate give
$$
               1-(\mathbb E_\pi |f|)^2\le (1-\lambda)/\Delta_+ .
$$
Use the bounded phase $u=f/|f|$, zero at zeros. It is skew in the two reflected arms. In the time correlation of this phase retain just the spectral component in $\Psi f$. All the other terms are nonnegative since $T$ has nonnegative spectrum. Consequently
$$
 \begin{aligned}
   \langle\Psi u,T^l(\Psi u)\rangle
       &\ge \lambda^l|\langle\Psi f,\Psi u\rangle|^2
        =\lambda^l(\mathbb E_\pi |f|)^2,\\
   1-\langle\Psi u,T^l(\Psi u)\rangle
       &\le (l+\Delta_+^{-1})(1-\lambda).
 \end{aligned}
$$
Now use (4) of the first link. Nullspace states satisfy the bound directly. This proves (1), including in the presence of eigenvalue multiplicity. If a reflection-even zero-momentum gap is unavailable, the first line still gives a restriction on the product of the phase lifetime and the squared mean amplitude.

## 2. A scale-independent normalization

At a fixed spatial shape, take $n$ ticks per scaled time unit, $l/n\to\tau>0$, and put
$$
 \overline R_\rho(\tau)=\liminf_{\rm mesh}\mathcal R_\rho(l).
$$
Let $G_+,G_-$ denote the corresponding lower gaps of the scaled logarithmic energies. If $G_+\ge g>0$, (1) shows that
$$
       G_-\ge
            \frac{(1-\rho^2)\overline R_\rho(\tau)}
                                      {48(\tau+1/g)} .              \tag{2}
$$
Indeed the lower limits of $n\Delta_\pm$ are the corresponding logarithmic gaps, with infinity allowed. This follows by monotonicity and $n(1-e^{-a/n})\to a$ for fixed $a$. No spacing factor is lost.

In reverse, a state of scaled energy at most $\delta$ in the odd space on some further extraction with $G_+\ge g$ forces
$$
 \limsup_{\rm mesh}\mathcal R_\rho(l)
           \le \frac{48\delta}{1-\rho^2}(\tau+1/g)                  \tag{3}
$$
on a sequence realizing that energy. In particular on such a sequence the upper probability, with the padding limit taken first, that $d_\rho(W)\le D$ is at most the right side of (3) times $1+D^2$. Thus if $\delta(\tau+1/g)\to0$, a uniformly positive probability of a bounded count is impossible. For fixed $\rho$, every fixed positive quantile of the count must be at least of order $[\delta(\tau+1/g)]^{-1/2}$, allowing the integer rounding and slack in (3).

The two walls are the same size as in the [earlier sharp-cut argument](WILSON_ODD_REFLECTION_COST.md). Here the record runs through time and the singular values being counted are correlations across a positive time separation. This gives a different sufficient test. An upper estimate on these counts for the Wilson law is open.

