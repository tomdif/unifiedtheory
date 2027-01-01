# Two resamplings of the inner cuts

27 December 2026 (New York) · Conditional result for review · [Fixed-box result](WILSON_SMALL_BOX_TAIL.md) · [Binary operator estimate](WILSON_DECISION_SPECTRUM.md) · [Numerical constants](WILSON_DECISION_BOUNDS.md)

## 1. An event inequality on the same Wilson cube

Assume the analytic and reconstruction hypotheses of [the one-angle implication](WILSON_ONE_ANGLE.md). We give a different sufficient dynamical estimate. Use its four spatial cuts at physical times $0,\ell,2\ell,3\ell$, denoted by $U,X,Y,W$. Keep the two end cuts $I=(U,W)$ unchanged throughout. Start in the true joint law. Write $X^{(0)}=X$ and perform two rounds, $i=0,1$, using independent sampling randomness for each conditional draw:
$$
    Y^{(i)}\sim\mathcal L(Y\mid X=X^{(i)},W),\qquad
    X^{(i+1)}\sim\mathcal L(X\mid U,Y=Y^{(i)}).
$$
One may use $Y$ itself in the first round. Each draw is the middle cut of a length-$2\ell$ Wilson bridge. The construction uses a length-$3\ell$ arc in the **original** periodic law and no new coupling.

For a real reading $A=A(I,X)$ put
$$
         p_k(A)=\mathbb E\big(A(I,X^{(0)})-A(I,X^{(k)})\big)^2 .
$$
For a bit this is the probability of disagreement. Allow arbitrary decisions depending on both end cuts. One may restrict to separate spatial gauge invariance on every observed cut. Each of the following hypotheses is sufficient on its own, with mesh limit before volume limit:
$$
 \boxed{\begin{array}{ll}
 \overline{\lim}\ \displaystyle\sup_{A\in\{0,1\}}
          [p_2(A)-1.02 p_1(A)]=0, &\text{binary decisions},\\[2mm]
 \overline{\lim}\ \displaystyle\sup_{A\in\{-1,0,1\}}
          [p_2(A)-1.04 p_1(A)]=0, &\text{three-valued readings}.
 \end{array}}                                                       \tag{1}
$$
In the second line a change from $-1$ to $+1$ costs four. Both hypotheses are **open**. The numerical factors are sufficient and are not asserted optimal. There is no division by the frequency of a change. A positive answer to either test gives
$$
              m_{\rm selected}\ge\frac1\ell
                                    \operatorname{arcosh}(50/49).
                                                                    \tag{2}
$$
These are comparisons of probabilities or second moments on a fixed number of conditional draws. A test on a list chosen independently of the mesh is generally insufficient.

## 2. The exact real-valued test behind (1)

Let $C$ send a reading of $I,X$ to its conditional mean given $I,Y$, and set $T=C^*C$ on $L^2(I,X)$. Then $T$ is self-adjoint Markov with spectrum in $[0,1]$. It is exactly the transition in one round, by the Markov property of full time cuts. Thus
$$
 \begin{aligned}
     p_1(A)/2&=\langle A,(1-T)A\rangle,\\
    (p_2(A)-p_1(A))/2&=\langle A,T(1-T)A\rangle .
 \end{aligned}                                                       \tag{3}
$$
Both are nonnegative. For $0<\rho<1/2$ the following is a sufficient real-valued hypothesis for the rate $\ell^{-1}\operatorname{arcosh}(1/(2\rho))$:
$$
       \overline{\lim}\ \sup_{|A|\le1}
                    [p_2(A)-(1+\rho^2)p_1(A)]=0 .                 \tag{4}
$$
In particular this only asks for a bound on the change in disagreement over one further round. A component with eigenvalue tending to one has a vanishing multiplier in both lines of (3). It need not be predictable from $I$.

Here is the proof of sufficiency. On an interval of $m$ interior grid sites use $P_i$ for the conditional projection omitting site $i$ and $D_i=1-P_i$. Let $i,j$ be neighbors. For $|f|\le1$, take $A=P_i f$ so $A$ still reads site $j$. With the outside cuts held fixed the two projections on the functions of this pair implement the two successive conditional draws. On the range of $P_i$, their composition $P_i P_j P_i$ is $T$ in the corresponding order. The extra exterior cuts are allowed as parameters by generating their conditional law given the end cuts from an independent uniform seed, as in [the four-cut calculation](WILSON_FOUR_CUT_ANGLES.md#2-the-two-neighboring-projections). Use time reflection for the reversed order. Consequently (3)–(4) imply
$$
       \|D_i P_j P_i f\|^2
          \le\rho^2\|D_j P_i f\|^2+\epsilon,\qquad
                               \overline{\lim}\ \epsilon=0.        \tag{5}
$$
Indeed the left side is $\|P_j A\|^2-\|P_i P_j A\|^2$, the second line of (3). The norm on the right before squaring is precisely the square root of the first line there.

Estimate (5) is exactly the step needed in [the projection recursion (3)](WILSON_FOUR_CUT_ANGLES.md#2-the-two-neighboring-projections). Thus the recursion, stopped estimate, [fixed-box removal of the residual](WILSON_SMALL_BOX_TAIL.md), and [passage to the mass](WILSON_ONE_ANGLE.md#3-passing-to-the-mass) all apply. In particular one must use a way of removing almost unchanged readings that does not first require the full conditional prediction fraction.

For orientation, the one-angle bound implies (5) by the calculation in that proof. The converse need not hold for a general pair of observations. Take $I$ constant and two fair signs with correlation $a\to1$. On the mean-zero subspace $T=a^2$. The left side of (4) before the limit is at most $2(1-a^2)$, while the conditional variance fraction for the first sign is $1-a^2$. This example only illustrates the difference between the operator assumptions.

## 3. Why bits can suffice

Apply [the binary operator estimate](WILSON_DECISION_SPECTRUM.md) and [the checked constants](WILSON_DECISION_BOUNDS.md) with $T$ as above. Each line in (1) gives for every weak limit of spectral measures on uniformly bounded tests
$$
                          \mu((.49^2,1))=0.
$$
This includes sequences of readings, all taken in the same allowed invariant subspace. That subspace is closed under level sets and the two conditional projections preserve invariance in the corresponding source and target spaces. Integrate the continuous polynomial $(x-.49^2)(1-x)$ against the spectral measures. Its limiting integral is nonpositive, including at $x=1$. By taking sequences witnessing any proposed positive deficit, (4) follows with $\rho=.49$. This proves (2).

A sharpened test requiring only binary decisions but allowing more rounds is given in [the discussion of powers](WILSON_DECISION_BOUNDS.md#3-a-rate-criterion-with-more-rounds).
