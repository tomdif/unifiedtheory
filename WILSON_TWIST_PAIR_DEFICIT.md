# Counting pairs of distinct states with the same center signs

28 December 2026 · Analytic comparison for review · [Ninth level](WILSON_NEUTRAL_NINTH_LEVEL.md) · [Neutral purity](WILSON_NEUTRAL_PURITY.md) · [Exact checks](scripts/wilson_twist_pair_checks.py)

## 1. A test without a twisted double-length partition

Take a finite periodic $SU(2)$ Wilson spatial rectangle. For integer time $s\ge1$ let $Z_a(s)$ denote the partition with a center element $a\in(\mathbb Z/2)^3$ inserted at temporal closing, so $Z(s)=Z_{a=0}(s)$ is ordinary. Equivalently insert the corresponding spatial seam flips in the time trace. Let $Z^\sigma(s)$ denote the trace projected to character $\sigma$, with $Z^0$ the neutral one. Use the same transfer normalization throughout. Write
$$
 \boxed{\displaystyle
     R(s)=\frac{\sum_a Z_a(s)^2}{8 Z(2s)}-1,\qquad
     F^0(s)=1-\frac{Z^0(2s)}{Z^0(s)^2}.}                            \tag{1}
$$
All twists in $R$ have length $s$. The only double-length measurement is the ordinary partition. On a cube only the four twist weights $|a|=0,1,2,3$ are needed, with multiplicities $1,3,3,1$. The ratio is invariant under per-tick scalar normalization.

For every such lattice,
$$
        \boxed{0\le \frac{F^0(s)}{8(1-F^0(s))}\le R(s).}            \tag{2}
$$
In particular $F^0(s)\le8R(s)/(1+8R(s))$. Also for the first neutral logarithmic gap $\gamma^0$ in lattice units,
$$
            R(s)\ \ge\ \frac{2x}{8+x^2},
                 \qquad x=e^{-s\gamma^0}.                            \tag{3}
$$
In particular $R(s)<2/9$ implies $x\le 8R(s)/(1+\sqrt{1-8R(s)^2})<1$. This constant uses the seven nontrivial characters explicitly.

To see this, let $\lambda_{\sigma,j}$ be transfer eigenvalues in Perron units in decreasing order within a sector and write $z,z^\sigma$ for the corresponding traces. Character orthogonality gives
$$
      R(s) z(2s)=\sum_\sigma\left(z^\sigma(s)^2-z^\sigma(2s)\right)
        =\sum_\sigma\sum_{j\ne k}
                   (\lambda_{\sigma,j}\lambda_{\sigma,k})^s .      \tag{4}
$$
In particular each of the eight sector minima may be arbitrarily close in energy to the vacuum without generating a term by itself. The difference counts ordered distinct labels in a sector, including multiplicities. Equivalently each unordered pair occurs twice in the exterior square. Twisted Wilson partitions are nonnegative by the positive configuration kernel. Hence $z^\sigma(t)\le z^0(t)$ by Fourier inversion and $z(t)\le8 z^0(t)$. Keeping the neutral term proves (2). Since $z^0(2s)\le z^0(s)$ one has $z^0(s)\le (1-F^0(s))^{-1}$.

For (3), keep the eight sector leaders and the second neutral state. Write $Y$ for the sum of the remaining eigenvalues to power $2s$. Each remaining label pairs in (4) with its own sector leader in both orders. These pairs are distinct from the two pairs involving just the neutral leaders. Thus
$$
       R(s)\ge\frac{2x+2Y}{8+x^2+Y}\ge\frac{2x}{8+x^2}.
$$
The last expression increases on $[0,1]$, giving the stated inversion. No hypothesis of small electric gaps is used in this argument.

## 2. A converse at twice the time

Write $\Delta=1-e^{-\gamma^0}$. The [one-per-character bound](WILSON_NEUTRAL_NINTH_LEVEL.md#1-which-gap-a-full-spectrum-measures) gives $1-\lambda_{\sigma,2}\ge\Delta/4$ **within each character**, regardless of the other sector minima. Every ordered pair in (4) contains at least one such excited label. Pay for half the time with that bound, then discard the distinctness restriction for the rest. This gives
$$
           R(2s)\le 8 e^{-s\Delta/4} z^0(s)^2
                     \le \frac{8e^{-s\Delta/4}}{(1-F^0(s))^2}.       \tag{5}
$$
Here $z(4s)\ge1$. In particular on any sequence $s\to\infty$ with $F^0(s)\to0$, one has $R(2s)\to0$. Indeed $1+x\le z^0(s)\le1/(1-F^0(s))$ gives $s\gamma^0\to\infty$, hence $s\Delta\to\infty$. This comparison keeps the same spatial rectangle on the two sides of (5).

## 3. The physical-size input it would suffice to prove

For spatial cubes of side $2s$ let $\epsilon_0\in(0,1)$ and $s_0$ be as in [the earlier one-cube neutral criterion](WILSON_NEUTRAL_PURITY.md#1-the-result-and-the-symmetry-issue). Under that theorem, a sufficient Wilson estimate at one $s\ge s_0$ is
$$
   \sum_a Z_a(s)^2
       \ \le\ 8 Z(2s)\left(1+\frac{\epsilon_0}{8(1-\epsilon_0)}\right).
                                                                    \tag{6}
$$
Indeed (2) implies its required neutral purity bound. The conclusion there is a neutral logarithmic gap of at least $5/s$ on cubes of side $L\ge2\lceil 3s/2\rceil$, together with the stated neutral trace bound. If (6) held along a refining family with ticks per physical unit $d\to\infty$ and $s/d$ bounded above, the resulting gap in physical units would be at least $5/\sup(s/d)$ on those cubes. Continuum existence, nontriviality, identification of fields and passage to the reconstructed theory remain separate.

Equation (4) proves the reverse inequality $\sum_a Z_a(s)^2\ge8Z(2s)$ exactly. The missing estimate is an **upper bound** on its excess. The polynomial winding construction controls individual leaders and supplies no such upper bound. In particular one cannot infer (6) from eight trial states or from disappearance of any one twist.

## 4. A fixed numerical threshold on the family of physical rectangles

One can avoid the unknown small constant in §3 by testing a larger family. Use the pressure, extraction and sector hypotheses and the finite constant $K$ of [the neutral tube criterion](WILSON_NEUTRAL_TUBES.md#1-the-test). At one sufficiently large physical $r$ put
$$
        Q=K\sqrt r\,(1+\log r)^{5/4},\qquad
        X_u=(r,r,ur),\qquad
          1/4\le u\le K r^{3/2}(1+\log r)^{-1/4}.
$$
Take spatial rectangles converging to these lengths with the same clock conventions as in that criterion. For $d$ ticks per unit put $s=\lfloor rd/Q\rfloor$. A sufficient estimate on them, for all sufficiently fine meshes, is
$$
            \boxed{\displaystyle
             \sum_a Z_a(s;X_u)^2\le\frac{26}{3} Z(2s;X_u).}          \tag{7}
$$
Indeed this is $R(s)\le1/12$. At $x=4/11$ the right side of (3) is $11/123>1/12$. Thus $x<4/11<1/e$ using $e<11/4$. It follows that $d\gamma^0>d/s\ge Q/r$. The estimate even retains a fixed margin in the exponent. Under the stated transfer extraction the first neutral gap satisfies the required physical lower bound on those rectangles. The cited criterion then applies. All periods and the clock must be taken within its common physical extraction. The proof only needs convergence of the neutral spectral data in the sense used there.

For the arithmetic at $4/11$, the fraction is $(8/11)/(8+16/121)=88/984=11/123$. There is a probability interpretation. Sample two energy eigenstate labels independently with probabilities $\lambda_{\sigma,j}^s/z(s)$, including multiplicities. Conditional on matching center characters, their probability of being the same label is $1/(1+R(s))$ by (4). Condition (7) asks for this probability to be at least $12/13$. This is a spectral statement and does not require any identification of eigenstates with individual Wilson configurations.

The lower bound on the sum in (7) is $8Z(2s;X_u)$. The unknown upper estimate therefore allows a relative excess of one twelfth. This fixed tolerance applies to the **family** above. [The subsequent single-cube argument](WILSON_TWIST_CUBE_PROPAGATION.md) propagates this tolerance from one shape at a fixed aspect ratio under the cited estimates. No Wilson estimate proving (7) is supplied here.

