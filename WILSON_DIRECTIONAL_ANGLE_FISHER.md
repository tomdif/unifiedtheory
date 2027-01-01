# A uniform directional Fisher bound for a complete Wilson angle slice

27 December 2026 · Proof for review · [Local right inverse](WILSON_LOCAL_PLAQUETTE_LIFT.md) · [Consequences](WILSON_ANGULAR_SHIFT_CONSEQUENCES.md)

## 1. Law and statement

Use the four-dimensional $SU(2)$ Wilson law and the spatial angular list of [the local lift](WILSON_LOCAL_PLAQUETTE_LIFT.md). Thus $h=(1+b)^{-1/2}$, $b\ge0$ and
$$
                  r_f=h^{-1}\arccos(\operatorname{Re}H_f)
$$
for all $n$ spatial plaquettes on the time slice. Put $\mathcal O$ equal to all links outside this slice, including all temporal links. In either periodic or stationary time, the conditional law of the complete list $r$ given $\mathcal O$ has a Lebesgue density $p_{\mathcal O}$ on $\mathbb R^n$, extended by zero outside its support. Its square root has weak first derivatives. For every deterministic real vector $w$,
$$
   \boxed{\displaystyle
     4\,\mathbb E\int_{\mathbb R^n}
            |\partial_w\sqrt{p_{\mathcal O}}|^2\,dr\le C |w|^2 .}      \tag{1}
$$
The expectation averages over the exterior. The constant is independent of $b$, the spatial volume and the temporal period. Periods are as in the lift proof. The same bound holds given any smaller exterior information, including no exterior. More generally for any deterministic linear map $R$ with orthonormal rows, the law of $Rr$ satisfies (1) in its own dimension. The matrix of expected Fisher information has bounded operator norm even when the number of rows grows.

## 2. Divergences in the Gibbs measure

Let $V_f$ be the local lift. At fixed $\mathcal O$, the spatial links have density $\rho_{\mathcal O}$ with respect to product Haar. Use the weak divergence on the slice
$$
       \xi_f=-h\,\operatorname{div} V_f
                    -h\, V_f\cdot\nabla\log\rho_{\mathcal O}.           \tag{2}
$$
The components use the orthonormal quaternion frames of the lift. Their frame vectors are divergence free in Haar, so only derivatives of the components appear in the first divergence. Then
$$
             \mathbb E\,\xi_f^2\le C,\qquad
          \mathbb E\left|\sum_f w_f\xi_f\right|^2\le C|w|^2.           \tag{3}
$$
For the first term of (2) use [the derivative bound (1)](WILSON_LOCAL_PLAQUETTE_LIFT.md). For the second term the scaled score at link $i$ is bounded by
$$
              C h b\sum_{p\ni i}|\operatorname{Im}H_p| .
$$
This has bounded fourth moment by the [Wilson face bound](WILSON_FACE_LAPLACE_ORDER.md), including both temporal faces. Use $|\operatorname{Im}H_p|^2\le2(1-\operatorname{Re}H_p)$ and $h^2 b\le1$. Combine by Hölder with the fourth moment of $V_f$ and the bounded number of output links. All moments are in the actual Wilson probability.

Each $\xi_f$ is a local function, depending only on the 23 spatial faces of the lift and on links of plaquettes incident to its output links. Its mean conditional on all links except the output links is zero, by integration by parts in those links. Indeed this holds against every bounded function independent of the output links, first by testing with smooth functions of the other slice variables at fixed $\mathcal O$ and then by density. The same follows directly by the regularized fields of the lift proof. Thus $\mathbb E[\xi_f\xi_g]=0$ unless the finite neighborhood for $g$ meets the output links for $f$. Each row has at most a fixed number of possible nonzero entries, since the neighborhoods have fixed radii. The second inequality in (3) follows by Cauchy and the row bound.

For smooth compactly supported $\phi$ and almost every exterior the chain rule now gives
$$
 \mathbb E[\partial_w\phi(r)\mid\mathcal O]
                =\mathbb E[\phi(r)\,\xi(w)\mid\mathcal O],
                    \qquad \xi(w)=\sum_f w_f\xi_f .                    \tag{4}
$$
Indeed the angle on $SU(2)$ is distance from identity and hence Lipschitz, smooth off two points. Composition with the word has a weak derivative given by the chain rule away from the null set of central holonomies. Test (2) using this composition by Sobolev approximation at fixed finite volume, and apply the exact local right-inverse identity. All componentwise statements hold together on the finite slice. One can use a countable dense set of test functions and pass to all tests in (4).

## 3. Passing to the density

The map from the spatial group variables to $r$ has full row rank almost everywhere, by the right inverses and positivity of the Wilson density. Thus the law of $r$ is absolutely continuous, also conditionally for almost every exterior. For example cover the open full-rank smooth set by countably many charts in which $r$ is part of a smooth coordinate system and use Fubini. The remainder is null. A linear projection with orthonormal rows has the same property, and mixtures preserve absolute continuity.

Write $p=p_{\mathcal O}$ and $u(r)=\mathbb E[\xi(w)\mid r,\mathcal O]$. Then (4) means, on the entire Euclidean space, that $\partial_w p=-u p$ in distributions. Jensen and (3) give
$$
                 \mathbb E\int |u|^2 p\le C |w|^2 .
$$
Thus $p$ has weak first derivatives in $L^1$ in each direction for almost every exterior. To pass to the square root use $\sqrt{p+\delta}-\sqrt\delta$ for $\delta>0$. Its weak derivative is $-u p/(2\sqrt{p+\delta})$ by the Lipschitz chain rule. Dominated convergence in $L^2$ for both function and derivative yields $2\partial_w\sqrt p=-u\sqrt p$ with zero on the zero set of $p$. This proves (1), including the zero extension without an extra boundary measure.

For a smaller exterior condition down in (4). For the list $Rr$ use the test $\phi(Rr)$ and the direction $R^{\mathsf T}w$, whose length is $|w|$. A cutoff outside the compact range at the fixed lattice permits this test in (4). Repeat the score argument to obtain the asserted variants.

This is a bound for deterministic directions in an averaged conditional law. It does not bound the expectation of the largest conditional eigenvalue by the same constant or provide a uniform estimate at every pinned exterior.
