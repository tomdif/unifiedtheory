# A variance test with two possible distant Wilson cuts

29 December 2026 · Conditional implication for review · [Growing bands](WILSON_GROWING_BAND_INFORMATION.md) · [Quotient comparison](WILSON_QUOTIENT_OVERLAP.md) · [Checks](scripts/wilson_band_information_checks.py) · [Scalar steps](UnifiedTheory/Audit/WilsonBandInformationBounds.lean)

## 1. The missing single-box inequality

Take one ordinary periodic four-dimensional $SU(2)$ Wilson lattice, even time $j\ge4096$, spatial cube of side $96j$, coefficient $\beta>0$. Use ordinary spatial vertex and center orbits at each cut separately. Write $\mu$ for the one-cut orbit law. Draw two independent candidate orbits $y,y'$ with law $\mu$. Choose one by a fair sign $H$ and sample the Wilson ring conditional on the cut at $j/2$ having that orbit. Equivalently, take a real Wilson ring, mix its distant cut in random order with an independent one, and hide which is real. The joint sampling uses no comparison between different bare coefficients.

Grow a single closed band centered at time zero. Use
$$
          k=\lfloor 7j/16\rfloor,\qquad C=\frac{j^2}{128\beta},
         \qquad \epsilon=\frac1{10000}.
$$
There are at least $j/16$ ticks between either end of the final band and the distant cut. For each ordered pair let $P_{y,y'}$ be the **mixture** law of the band. Use the sum of squared gradients in the unit three-sphere metric on the band links. The following averaged estimate would suffice:
$$
 \boxed{\displaystyle
   \int\operatorname{Var}_{P_{y,y'}}(F_{y,y'})\,d\mu(y)d\mu(y')
     \ \le\ C\int\mathcal E_{P_{y,y'}}(F_{y,y'})\,d\mu(y)d\mu(y')
                             +\epsilon.}                          \tag{1}
$$
One explicit real test family of absolute value at most one, defined in §2, suffices. It is gauge invariant, center invariant on the band and antisymmetric in the candidates. No derivative in the two supplied candidates is taken. The order in (1) matters. The variance includes the uncertainty between the two alternatives at fixed pair. A bound for variance with the correct choice also disclosed would be weaker.

**Conclusion if (1) holds.** The variation $\delta$ of the two opposite cut orbits from independence is strictly below $1/32$. In particular the [quotient argument](WILSON_QUOTIENT_OVERLAP.md#1-the-criterion) gives
$$
                     z_0(mj)-1\le(17/50)^m\qquad(m\ge2)
$$
for the neutral thermal trace. For $j$ sufficiently large the [aspect comparison](WILSON_ASPECT_NINETY_SIX.md) and [propagation](WILSON_TWIST_CUBE_PROPAGATION.md#1-the-input-and-the-output) then give the proposed neutral gap $0.86/(96j)$ or better on all larger spatial cubes, under their stated inputs. A bounded physical $j$ along refinement would give a positive lower bound in physical units with the corresponding reconstruction and approximation assumptions. **Inequality (1) is open there.**

## 2. A general estimate for this experiment

Allow any spatial rectangle, $1\le k<j/2$, $C>0$ and $\epsilon\ge0$. Condition on $y,y'$ throughout the construction. Expose the band and use the outgoing Gaussian fronts and physical-link functions $B_n$ in [§§2–3 of the band proof](WILSON_GROWING_BAND_INFORMATION.md#2-continuous-reveal-inside-a-time-step), for target $H$. These are bounded in absolute value by one. The exterior is weighted by the choice of orbit, with the correct conditional normalization. This is covered by the single-band argument there. In particular a time-link gauge change at the last exposed slice still leaves the distant cut untouched. Instead of conditioning a probability on a null event abstractly one may fix a representative, then average over its spatial gauge and center orbit. The disintegration so obtained follows from orbit invariance. The hidden auxiliary sign is carried through the integrals even if the two candidates agree.

Write $V_n(y,y')$ for the squared norm of the posterior mean $M_n$ at that pair, and $v_n$ for its average over pairs. Put $c_*=3\sqrt3/\pi$ and $K=\sqrt{c_*\beta C}$. Use a deterministic decreasing profile
$$
    f_k=0,\qquad f_n=f_{n+1}+K^{-1}\sqrt{1+f_{n+1}^2},
       \qquad p_n=f_n-f_{n+1},\qquad
       F_{y,y'}=\frac1{f_0}\sum_{n=0}^{k-1}p_n B_n.                 \tag{2}
$$
This is the promised test. Its conditional mixture mean is zero. The orthogonal projections in [the band proof §4](WILSON_GROWING_BAND_INFORMATION.md#4-the-variance-retained-under-averaging) give
$$
  f_0^2\int\operatorname{Var}_{P_{y,y'}}(F_{y,y'})\,d\mu\,d\mu
             \ \ge\ f_0^2v_0+\sum_n f_{n+1}^2(v_{n+1}-v_n).
$$
Indeed each coefficient on a current increment lies between $f_{n+1}$ and $f_n$ and both are nonnegative. No projection along the sign is subtracted here. The gradient bound (6) there gives
$$
     C f_0^2\int\mathcal E_{P_{y,y'}}(F_{y,y'})\,d\mu\,d\mu
         \le K^2\sum_n p_n^2(v_{n+1}-v_n)
         = \sum_n(1+f_{n+1}^2)(v_{n+1}-v_n).
$$
Subtract and use (1). It follows that
$$
   \boxed{\displaystyle
        v_0\le\frac{v_k+\epsilon f_0^2}{1+f_0^2}
          \le\epsilon+\operatorname{sech}^2[k\log(1+1/K)] .}        \tag{3}
$$
For the last step use $v_k\le1$ and $f_n\ge\sinh[(k-n)\log(1+1/K)]$, by the addition formula as in the proof of (8) there.

The same argument applies to an arbitrary centered real or vector target of squared norm at most one on the disjoint exterior when using a strong variance estimate, with the obvious sum of component variances. In particular for the unconditioned Wilson law a variance bound for these scalar predictions controls the squared maximal correlation of the initial and remote records by the right side of (3) at zero error. This use alone does not bound their variation distance to independence.

## 3. From a two-choice test to variation of the full joint law

Write the joint orbit law against $\mu\otimes\mu$ as $r(x,y)$. For fixed $x$ put $R=r(x,y)$, $S=r(x,y')$ for the two independent candidates, $t=\mathbb E(R-1)_+$ and $p=\Pr(R>1)$. Then $\mathbb ER=1$ and $\delta=\int t\,d\mu(x)$. The mixture law at the first cut has density $(R+S)/2$ and its conditional mean sign is $(R-S)/(R+S)$. The raw spatial cut gives the same mean by gauge and center invariance. Hence
$$
  v_0=\int\mathbb E\frac{(R-S)^2}{2(R+S)}\,d\mu(x)
          \ \ge\ \int\frac{2t^2}{1+t^2}\,d\mu(x).                  \tag{4}
$$
To prove this, restrict to $E=\{R>1,\ S\le1\}$ and its exchanged copy. On $E$ the unnormalized integral of $R-S$ is $t$, and that of $R+S$ is
$$
       2p(1-p)+(1-2p)t
          =\tfrac12[1+t^2-(2p-1+t)^2]\le (1+t^2)/2 .
$$
Apply Cauchy, treating a null event by $t=0$. The resulting lower bound is sharp at fixed $t$, by taking two values of $R$ with $p=(1-t)/2$ for $0<t<1$.

Although $L(t)=2t^2/(1+t^2)$ is not convex throughout $[0,1]$, for $0<a\le\sqrt2-1$ it has the global supporting tangent
$$
 L(t)-L(a)-L'(a)(t-a)=
 \frac{2(t-a)^2(1-a^2-2at)}{(1+t^2)(1+a^2)^2}\ge0 .
$$
Consequently $\delta\ge a$ forces $v_0\ge L(a)$. In particular $v_0<2/1025$ suffices for the strict variation bound at $a=1/32$. This comparison avoids a factor depending on the size of an orbit partition.

## 4. Constant check

For the parameters in §1, $\sqrt{128/c_*}>q=8.795$ using $\pi>3.1415$ and $\sqrt3<1.7321$. Since $\log(1+x)\ge x-x^2/2$ for $x\ge0$,
$$
       k\log(1+1/K)
          \ge (7/16-1/4096)(q-q^2/8192)>96/25 .
$$
The degree-ten Taylor polynomial of $\cosh$ at $96/25$ is greater than $93/4$. Thus (3) gives
$$
                v_0<1/10000+(4/93)^2<2/1025.
$$
This proves the implication. The [finite checks](scripts/wilson_band_information_checks.py) include rational comparisons, posterior identities and geometric derivative checks. They do not verify (1) in the refining regime. Making the band end only a few lattice spacings from the alternatives could make the choice almost perfectly readable even in a massive theory. The positive fraction reserved in §1 avoids that particular choice of geometry.

