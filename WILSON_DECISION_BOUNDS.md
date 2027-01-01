# Decision constants and a test using more rounds

27 December 2026 (New York) · Conditional deductions for review · [Operator proof](WILSON_DECISION_SPECTRUM.md) · [Two resamplings](WILSON_TWO_RESAMPLINGS.md) · [Checks](WILSON_DECISION_CHECKS.md)

## 1. Numerical inequalities

In (2) of [the operator estimate](WILSON_DECISION_SPECTRUM.md) use $d=1/50$ on bits, or $d=1/25$ if the original test includes all three-valued readings. The initial coarea argument uses **only bits** in both cases. Then use four replacements (3) with $k=2$ in the first case and $k=1$ in the second. The table gives strict upper bounds. The computation retains the full expressions between rows.

| quantity | bits | three values |
|---|---:|---:|
| $c$ | .318321 | .455983 |
| $\alpha$ | .058679 | .147054 |
| $r$ from (2) | .431516 | .783094 |
| first replacement | .297838 | .553195 |
| second | .254044 | .344461 |
| third | .242594 | .261608 |
| fourth | .239784 | .239545 |

Both last bounds are strictly less than $.2401=(.49)^2$. Thus the two decisions in [the application](WILSON_TWO_RESAMPLINGS.md) suffice for the stated $\rho=.49$. Converting between $d$ and the disagreement multiplier uses $1+d$ by (3) there. The [interval replay](scripts/wilson_decision_checks.py) checks all entries.

## 2. What the same two lags detect

For a two-state reversible positive transition with stationary fair signs and eigenvalue $a$ on the nonconstant direction, every nonconstant bit has
$$
              p_1=\tfrac12(1-a),\qquad p_2/p_1=1+a
                                         \quad (0\le a<1).
$$
More generally for a pair of centered binary observations with correlation $\rho$, the full round has nonconstant eigenvalue $a=\rho^2$, even for biased signs, by the one-dimensional centered spaces. For a binary symmetric transfer bridge with persistence $t$ on each step the correlation is $t/(1+t^2)$ in absolute value for either choice of the two pinned signs. This follows by normalizing the weights $(1+t u x)(1+t x y)(1+t y w)$.

In particular for an individual binary bridge, a ratio just below $1.25$ would be enough for the strict correlation. With general data the coarea proof only gives the indicated sufficient decision thresholds. An example of the loss from binary testing is the stationary Gaussian transition
$$
                 X'=a X+\sqrt{1-a^2}\,Z
$$
on standard normal variables with independent $Z$. The linear reading has ratio $1+a$ and its truncations approach that value. The sign bit has ratio $\arccos(a^2)/\arccos(a)$ by uniform angles of a planar Gaussian. At $a=1/4$ it lies between $1.14425$ and $1.14426$. This calculation concerns that particular decision.

## 3. A rate criterion with more rounds

Keep the assumptions of [the two-round application](WILSON_TWO_RESAMPLINGS.md). On the same conditional chain put
$$
          a_k=\overline{\lim}\ \sup_{u\ \rm bit}
                                      [p_{k+1}(u)-p_k(u)] .
$$
The sequence involves no limit in the number of rounds at a fixed mesh. For any $0<\rho<1/2$ the following criterion gives $m\ge\ell^{-1}\operatorname{arcosh}(1/(2\rho))$:
$$
                 \boxed{\displaystyle
                   \liminf_{k\to\infty} a_k^{1/k}\le \rho^2 .}    \tag{1}
$$
In fact (1) and the real bounded test (4) of that application are equivalent.

For the forward direction $p_{k+1}-p_k=2m_k$ and $m_k$ is a positive quadratic form. For $|f|\le1$ decompose $f$ into its integral of bits on $[-1,1]$ minus one. Constants have zero seminorm, so the triangle inequality gives
$$
                     \overline{\lim}\ m_k(f)\le 2a_k.
$$
A weak limit of spectral measures of $f$ thus satisfies $\int x^k(1-x)\,d\mu\le2a_k$ for every fixed $k$. Any compact interval of $(\rho^2,1)$ of positive mass forces the lower limit in (1) to exceed $\rho^2$. Hence the real test follows by integrating $(x-\rho^2)(1-x)$.

Conversely the real test applied to $p(T)f$ with any polynomial $p$ and appropriate sup scaling gives $\int (x-\rho^2)(1-x)|p(x)|^2d\mu\le0$ for every such limit measure. As before this excludes the open interval $(\rho^2,1)$. For bits the measure has mass at most one and the atom at one makes no contribution. Taking a sequence realizing each fixed $a_k$ then gives $a_k\le 2\rho^{2k}$. This proves (1) even with an upper limit.

## 4. An alternative allowing independent copies

Here is a stronger numerical tolerance under a different hypothesis, still testing only two rounds. At the same mesh and period take any fixed $n\ge1$ independent copies of the entire experiment, including independent end cuts. Test every bit of the $n$ current readings and their end cuts. For $0<s<1/4$ put
$$
           R(s)=\frac{\arccos(s^2)}{\arccos s}.
$$
Assume, for each fixed $n$ separately,
$$
         \overline{\lim}\ \sup_{u\ \rm bit}
                               [p_2(u)-R(s)p_1(u)] =0 .             \tag{2}
$$
Then the real test holds with $\rho=\sqrt{s}$ on the single experiment. For example, at $s=.49^2$ a multiplier of $1.139$ suffices, since $R(s)>1.139$. No uniformity in the number of independent repetitions is required.

To prove this, suppose some weak limit on a bounded real sequence $f$ charges $(s,1)$. Choose a support point $a$ in this interval. Use a polynomial multiple $g=p(T)f$ and center it by subtracting its ordinary mean. One can choose $p(1)=0$ so this subtraction vanishes identically. Fix a sufficiently small compact neighborhood of $a$ in the interval. By approximating a continuous bump nonzero at $a$ by $(1-x)$ times a polynomial, one obtains a limiting variance $v>0$ and first two normalized moments $r_1,r_2$ as close to $a,a^2$ as desired. Since
$$
         \frac{d}{dt}\arccos(\cos^2 t)
                       = \frac{2\cos t}{\sqrt{1+\cos^2 t}}
                             \qquad(0<t<\pi/2)
$$
is strictly decreasing, $R$ is strictly increasing on $(0,1)$. Thus $\arccos(r_2)>R(s)\arccos(r_1)$ is achievable.

Pass to a subsequence with a joint limiting law for $g$ at times $0,1,2$ by its fixed uniform bound. The limit has common mean zero, variance $v$ and the indicated lag correlations. Independent repetitions pass to product limits for fixed $n$. On those limits use the bit that the sum of the $n$ readings exceeds a fixed threshold $t$. Choose $t$ outside the at most countable set of atoms of all finite sums in the limiting marginals. This permits passage of (2) for every $n$ at the same threshold. Now take $n\to\infty$. The two bivariate central limit theorems give disagreement probabilities tending to $\arccos(r_i)/\pi$ since $t/\sqrt{nv}\to0$. The strict inequality contradicts (2). Thus the support and real test follow.

These alternatives are statements of what would suffice. No two-round comparison or long-round rate for the Wilson posterior is obtained here.
