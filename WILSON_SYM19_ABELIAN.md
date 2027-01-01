# Why the abelian toron coefficient vanishes

25 December 2026 AST · Proof for review · [Route B Wave 26 §2](mass_gap_swarm_20261221/route_b_affinity/WAVE26_COUPLED_HK_ECOVER_POLCHINSKI_LSI_AND_1LOOP_CLIFT.md) · [Wave 28 Gaussian audit](WILSON_SYM19_ZONE.md)

## 1. Compact angles in the fiber

Wave 28 assigns the abelian zeros directly in the numerical output. There is an analytic reason in the earlier Wave 26. We supply a periodic trial function for its winding step. A local log of a single link is unsuitable before fixing the gauge. An individual fine link touching an interior site can even be exactly Haar by gauge symmetry, and a branch cut of measure zero can carry a jump in a weak derivative.

Take the abelian group $U(1)$, equivalently $O(2)_0$. Use the four-dimensional periodic $2:1$ blocking with $N$ coarse sites and even fine sides at least four. At each coarse link take the polar average $\Phi$ of the sym19 paths with positive weights, and condition on $V$ using independent normalized pin densities proportional to $\exp(\alpha b\cos(\arg\Phi-\arg V))$ with fixed $\alpha>0$. The fine law before the pin is Wilson at $b$. A zero average has Haar measure zero by analyticity and the nonzero value at the identity, and can be assigned arbitrarily there.

Let $v$ add $1/\sqrt N$ to the angle speed of every coarse link in one direction $\mu$ and zero on the others. The corresponding fine vector $X$ adds $1/(2\sqrt N)$ to each link in direction $\mu$. Its squared norm is four. Let $\nu_V$ denote the conditional fine law and $C(V)$ the harmonic lift in direction $v$, the squared dual norm of $f\mapsto \partial_v\mathbb E_{\nu_V} f$ with respect to $\mathbb E_{\nu_V}|\nabla f|^2$ on fine functions.

Then
$$
  \boxed{\quad 0\le 4-C(I)\le C_N e^{-c_N b},\qquad
          0\le 4-\mathbb E_V C(V)\le C_\alpha e^{-c_\alpha b} .\quad} \tag{1}
$$
In the second inequality the expectation is in the actual coarse marginal and the constants are independent of volume. These estimates concern the constant toron direction. There is no claim about lifts of unrelated observables or the disconnected component of $O(2)$.

The exact simultaneous twist by $tX,tv$ preserves all plaquettes and the pin. Each path transforms by its endpoint difference, even for a path crossing the periodic boundary. Thus for any smooth periodic fine function
$$
           \partial_v\mathbb E_{\nu_V} f=\mathbb E_{\nu_V} X\cdot\nabla f,
   \qquad 4-C(V)=\inf_f\mathbb E_{\nu_V}|X-\nabla f|^2 .              \tag{2}
$$
The second identity is orthogonal projection onto the closure of gradients. One may restrict to functions invariant under gauge transformations equal to the identity at the coarse sites, by averaging. At each finite volume and $b$ the conditional density is bounded above and below by positive constants, so the definition also agrees with the weak Poisson problem.

## 2. A local trial with cancellation of the connecting edges

For each coarse link $e=(x,\mu)$ and each of the eight offsets $o$ with entries $0,1$ in the three other directions, take a path $A_{eo}$ from $2x$ to $2x+2\mathbf e_\mu$. First follow any fixed ordered transverse path to $2x+o$, take the two positive $\mu$ steps there, then undo the same transverse path translated by two steps. Use the same order at every $x$. Also write $A_{eo}$ for its product. Take a smooth periodic real function $\ell$ of an angle equal to the angle for $|\theta|\le\pi/3$, with bounded derivative. At the fixed $V$ in (2) test with
$$
                 f_V=\frac1{2\sqrt N}\sum_{e\parallel\mu,o}
                         \ell(\arg(A_{eo}\overline{V_e})).
$$
Treat $V_e$ as a fixed parameter of this trial during the differentiation in (2). With all $\ell'$ replaced by one, its fine gradient is exactly $X$. Indeed every positive $\mu$ link occurs once, and the two sets of transverse connectors cancel after reindexing $x$. Every fine link occurs in at most a fixed number of paths including multiplicities. Cauchy–Schwarz on the incident paths gives
$$
    4-C(V)\le\frac{C}{N}
           \sum_{e\parallel\mu,o}\nu_V\{|\arg(A_{eo}\overline{V_e})|>\pi/3\}.
                                                                    \tag{3}
$$

Each $A_{eo}$ differs from the straight product by at most six plaquettes as a product of group elements, by sliding successive transverse steps past the two $\mu$ links. Each path in the polar average differs by at most four. If the finitely many involved plaquette angles and the pin error for $e$ are at most $\epsilon=\pi/66$ in absolute value, the averaged phase is within $4\epsilon$ of the straight phase by convexity of the cone. The event in (3) is excluded since $11\epsilon<\pi/3$.

For $V=I$ such a bad plaquette or pin costs at least $\min(1,\alpha)(1-\cos\epsilon)b$ in the nonnegative action. At fixed volume a neighborhood of the identity has positive Haar mass and cost below half this amount, proving the first bound of (1). This argument also works if the fixed background is sufficiently near the identity, with neighborhood allowed to depend on volume.

For the second bound integrate (3) in the marginal of $V$. The pin error then has the normalized single-circle density, with an exponentially small tail. For any fine face $p$,
$$
       \mathbb E e^{-b\cos\theta_p}
               = Z_{\rm delete\ p}/ Z\le I_0(b)^{-1}.
$$
Indeed expanding the factor of that face, its constant Fourier term already contributes $I_0(b) Z_{\rm delete\ p}$ and the other terms integrate nonnegatively by nonnegative Fourier coefficients of all Wilson factors. The series converge absolutely at finite volume. Markov's inequality gives a tail bound $e^{b\cos\epsilon}/I_0(b)$, exponentially small by integrating $I_0$ on $[-\epsilon/2,\epsilon/2]$. There are a bounded number of faces per path comparison, and $8N$ terms in (3). This proves (1).

## 3. The formal thermal Hessian

At the identity the only zero modes of the fine conditional quadratic form are the interior gauge directions. Indeed a zero vector is curl free with zero blocked line sums. A closed fine field with zero sums on all straight coarse lines has zero periods and is a gradient of a potential constant on the coarse sites. Thus the reduced minimum is nonsingular and continues locally. Along the toron twist the minimizing configuration translates by exactly $X$ by the abelian symmetry, for every nearby coarse background. This vector is perpendicular to all fine gradients by summation around the periodic lines. Hence the squared speed of the minimum modulo the interior gauge group is exactly four throughout the neighborhood. Its second variation in the coarse field is zero. The abelian transverse constraint is also independent of the background.

Together with (1) this justifies both the vanishing flat coefficient and the zero projected classical thermal correction for the sym19 abelian controls. It is the twist symmetry, including the behavior of the nonlinear pin, that gives the cancellation. The bare abelian quartic term by itself is nonzero.
