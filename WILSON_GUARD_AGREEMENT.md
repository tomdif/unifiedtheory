# An agreement test for two disjoint records

27 December 2026 (New York) · Finite proof for review · [Band propagation](WILSON_GUARD_PROPAGATION.md) · [Continuum application](WILSON_GUARD_GAP.md)

## 1. Two separated readers

Let $\mathcal A,\mathcal B$ be any two random records with a given joint distribution. For an event $A$ read from $\mathcal A$ and $B$ read from $\mathcal B$ put
$$
        m=\tfrac12[\Pr(A)+\Pr(B)],\qquad
        q=\Pr(A\triangle B).
$$
For $0<\tau<1/2$ and $0<\phi\le1$, impose the following **hypothesis** on all such pairs:
$$
           \boxed{\quad \tau\le m\le1/2
                             \quad\Longrightarrow\quad q\ge2\phi m .\quad}   \tag{1}
$$
Complement both events to test the other half. This excludes a bit that the two readers can recover with very small disagreement relative to its minority probability. Events with minority probability below $\tau$ are unrestricted. There is no conditioning prescribed to the two readers.

Then for every real $h$ on the joint sample with values in $[-1,1]$,
$$
   R(h):=\mathbb E\operatorname{Var}(h\mid\mathcal A)+
         \mathbb E\operatorname{Var}(h\mid\mathcal B)
       \ \ge\ \frac{2\phi^2}{4+\phi^2}
                              (\operatorname{Var}h-16\tau).        \tag{2}
$$
One may restrict to invariant events when the two records transform separately, the joint law is invariant and the tests and their conditional means respect the symmetry. In particular an invariant version is available for compact groups by averaging conditional means before thresholding.

## 2. A direct level-set proof

Give the disjoint union of the two record spaces their marginal laws with mass half each. Call this probability $\pi$. The stationary ordered pair $(X,X')$ is a sample from the original joint law placed on the two sides in uniformly random order. For a set $C$ in the union the probability that exactly one endpoint belongs to $C$ is $q$, and its $\pi$-measure is $m$ in (1).

Write $\mathcal D(F)=\mathbb E(F(X)-F(X'))^2/2$. For $G$ between 0 and 2 supported on $\pi$-mass at most half, put $v=\int G^2\,d\pi$. Integrate (1) for $C=\{G^2>t\}$ over $0<t<4$. Omitting sets of measure below $\tau$ costs at most $4\tau$ in the integral of their measures. Cauchy–Schwarz on the difference of squares gives
$$
    2\phi(v-4\tau)
        \le \mathbb E|G(X)^2-G(X')^2|\le\sqrt{8v\mathcal D(G)} .
$$
Thus $\mathcal D(G)\ge(\phi^2/2)(v-8\tau)$, trivially if $v\le8\tau$, and otherwise by squaring. For $-1\le F\le1$ take each of its two nonnegative deviations from a median. Their supports each have mass at most half and their energies add to at most $\mathcal D(F)$ by the opposite monotonicities. The sum of their second moments is at least the variance about the mean. Therefore
$$
              \mathcal D(F)\ge
                          (\phi^2/2)(\operatorname{Var}_\pi F-16\tau).
$$
Use $F=\mathbb E[h\mid\mathcal A]$ on one side and $F=\mathbb E[h\mid\mathcal B]$ on the other. Their means are equal, so
$$
 \operatorname{Var}_\pi F=\operatorname{Var}h-R(h)/2,\qquad
               \mathcal D(F)\le R(h)
$$
by inserting $h$ between the two values and using the squared triangle inequality. Substitution proves (2).

## 3. One reader and a conditional repeat

There is a version with just one unknown event. Keep $\mathcal B$, and conditionally draw $\mathcal A'$ with the same law as $\mathcal A$, independently of $\mathcal A$. Put $p_*=\min(\Pr(A),1-\Pr(A))$ and $a=\Pr(A\mid\mathcal B)$. For any event $B$ determined by $\mathcal B$,
$$
 \Pr(\mathbf1_A(\mathcal A)\ne\mathbf1_A(\mathcal A'))
          =2\,\mathbb E[a(1-a)]\le2q .
$$
This also follows by comparing both readings with the same $\mathbf1_B$. For $0<\phi<1$, a sufficient hypothesis for (1) is therefore
$$
    \boxed{\displaystyle
       \mathbb E[a(1-a)]\ge \frac{2\phi}{1-\phi}\,p_*
              \quad\text{for every }A\text{ with }p_*\ge(1-\phi)\tau .}    \tag{3}
$$
Indeed if $q<2\phi m$ with $\tau\le m\le1/2$, then $|\Pr(A)-m|\le q/2$ and $p_*>(1-\phi)m$. This contradicts (3). For a nonvacuous numerical choice one can take $\phi\le1/10$.

Conversely a failure of (1) gives two events with absolute covariance at least $(1/2-\phi)m$. In fact $\Pr(A\cap B)=m-q/2$ and $\Pr(A)\Pr(B)\le m^2$, giving the stated inequality. Crucially their **relative** error in predicting one another is at most $2\phi/(1-\phi)$ compared to either minority probability.

In [the propagation bound](WILSON_GUARD_PROPAGATION.md), take $k\ge 260u$, $\tau=e^{-u}$ with $u\ge1$, and $\phi=26u/k$. Since $2\phi^2/(4+\phi^2)\ge .4\phi^2\ge256u^2/k^2$, (1) gives (2) of that proof with right side $26e^{-u}$. The conclusion allows a vanishingly small relative error threshold in (1) when $k/u$ grows.
