# A gap criterion inside one bounded four-dimensional region

27 December 2026 (New York) · Conditional result for review · [Propagation](WILSON_BOX_PROPAGATION.md) · [Multiplier proof](WILSON_BOX_MULTIPLIERS.md) · [Checks](WILSON_CUBE_THRESHOLD_CHECKS.md)

## 1. A test whose support stays bounded in space and time

Take the original periodic four-dimensional $SU(2)$ Wilson laws, retaining the reconstruction, history, posterior and analytic hypotheses in [the one-angle implication](WILSON_ONE_ANGLE.md#1-the-remaining-dynamical-estimate) on the same family. Use the ordered upper limit, first refinement with $D$ ticks per physical unit, then physical period $P\to\infty$.

Fix a **single positive integer** $L$ in physical units. At each center $Li$ for $i\in\mathbb Z^4$ use the fine links with starting points in the closed cube $B_i$ of maximum radius $3L/4$. We use only nonwrapping finite patches of this grid. Write
$$
        P_i h=\mathbb E[h\mid\text{all links outside }B_i],
        \qquad D_i=1-P_i .
$$
Conditioning uses the original plaquettes meeting $B_i$, with all their other links held fixed. Any fixed radius strictly between $L/2$ and $L$ can be used, adjusting the small support radii below.

For $V=\{0,\ldots,n-1\}^4$ put $K=\sum_{i\in V}D_i$. Let $\mathcal C$ contain the union of these $n^4$ boxes and all links sharing a plaquette with a link of that union. Its side is at most $(n+1/2)L+4/D$ in physical units. Each update maps readings of $\mathcal C$ to readings of $\mathcal C$.

The following is a sufficient **open Wilson estimate**. For every real $|h|\le1$ on $\mathcal C$, require
$$
      \boxed{\displaystyle
              \|K h\|_2^2\ge\gamma\sum_{i\in V}\|D_i h\|_2^2-\epsilon,
                       \qquad \overline{\lim}\,\epsilon=0 .}       \tag{1}
$$
Use one uniform nonnegative error and **any one row** of the table. The second column is a sufficient lower bound on $\gamma$ for a positive mass. For an explicit mass of at least $\log(x)/L$, use the third and fourth columns together, in place of the second.

| $n$ | sufficient $\gamma$ | example $\gamma$ | $x$ |
|---:|---:|---:|---:|
| 6 | .871 | $99/100$ | $21/20$ |
| 8 | .608 | $7/10$ | $21/20$ |
| 10 | .443 | $1/2$ | $103/100$ |
| 12 | .336 | $2/5$ | $103/100$ |
| 16 | .211 | $1/4$ | $51/50$ |
| 20 | .145 | $1/5$ | $51/50$ |
| 24 | .105 | $1/8$ | $101/100$ |
| 32 | .063 | **$1/16$** | **$1001/1000$** |
| 48 | .030 | $1/24$ | $101/100$ |
| 64 | .017 | $1/40$ | $101/100$ |

For example $n=32$ uses the joint law of links in a region of limiting side at most $32.5 L$. With $\gamma=1/16$ the exact [weighted threshold](WILSON_BOX_MULTIPLIERS.md#3-the-numerical-certificates) is strictly below $.062463$ for $x=1001/1000$. There is no upper bound required on the number of fine links inside one such physical region. The marginal on $\mathcal C$ is taken from the original large period, including its true boundary distribution. Replacing it by an isolated cube with free or periodic boundary would change the hypothesis.

The positive thresholds in the table have not been proved for Wilson. This reduction removes full spatial cuts from the quantitative input. It uses both the short range of the original Wilson action and [the fixed-box theorem](WILSON_SMALL_BOX_TAIL.md) that tests bounded almost invariant readings against local time differences.

## 2. Boundary readings and two updates

Write $U$ for the union of the boxes and $Z=\mathcal C\setminus U$. Under the fine law, the two records on $U$ and $\mathcal C^c$ are conditionally independent given $Z$ by the plaquette factorization. In particular (1) works on **arbitrary** full readings. Generate the distant exterior given $Z$ using an independent seed. At each fixed seed the resulting reading is a function of $\mathcal C$ with the original bound, and $Z$ and the generated exterior do not change under any of the updates in $K$. Thus every term in the squared sum on that seed is obtained by substituting the same exterior into the corresponding true residual. Integrate the local inequality in the seed. This incurs the same $\epsilon$ once. Translation invariance gives the same result on every translate.

An equivalent test uses two conditional samples, each choosing one box uniformly from $V$ and refreshing it from the Wilson conditional distribution with fresh randomness. Start in the true law. If $p_j(h)$ is the expected squared change in the reading after $j$ steps, the one-step operator is $T=1-K/n^4$ and
$$
 \begin{aligned}
     p_1(h)&=2\langle h,Kh\rangle/n^4,\\
     p_2(h)&=2p_1(h)-2\|Kh\|^2/n^8 .
 \end{aligned}
$$
Consequently (1) means $p_2(h)\le(2-\gamma/n^4)p_1(h)+2\epsilon/n^8$. This comparison needs all bounded real readings. Near-constant readings and nearly unchanged decisions do not require division by a small variance.

A lower bound $\langle h,Kh\rangle\ge\gamma \mathbb E\operatorname{Var}(h\mid Z)-\epsilon$ would also suffice. Indeed $Kh$ has conditional mean zero given $Z$. Set $e=\langle h,Kh\rangle$. By Cauchy–Schwarz $\|Kh\|^2(e+\epsilon)\ge\gamma e^2$, giving (1) with error $\gamma\epsilon$. A uniform lower bound on the gap for every fixed $Z$ is stronger still.

## 3. Passage to the local field

Let $x>1$ satisfy the strict threshold in [the multiplier calculation](WILSON_BOX_MULTIPLIERS.md). For (1) the [weighted propagation result](WILSON_BOX_PROPAGATION.md) gives
$$
 \overline{\lim}\,|C_F(kL)-C_F((k+2)L)|\ \le\ C x^{-k},
           \quad C_F(t)=\mathbb E[(\Theta F)\tau_t F]\quad(k\ge1)
$$
on all real $|F|\le1$ in a fixed small open positive-time cube. Its size can be chosen independently of the fine mesh and $k$. By the [reflected spectral measure argument](WILSON_ONE_ANGLE.md#3-passing-to-the-mass), no positive energies below $\log(x)/L$ survive on the selected fields under the reconstruction assumptions. In particular stationary weight is permitted. This proves the implication.
