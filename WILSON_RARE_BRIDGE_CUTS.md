# When a slow state is absent from a list of bridge cuts

28 December 2026 · Model obstruction and sampling alternative · [Bridge decisions](WILSON_BRIDGE_SIGN_TESTS.md) · [Concentration](WILSON_BRIDGE_SAMPLE_SIZE.md)

## 1. A rare row in an ordinary sample

The leading exponential of the rank-one bound can be necessary for the two stated experiments on general finite symmetric transfers. This is a limitation on their sample law and score. We make no assertion that the example is a Wilson transfer.

Fix $M\ge1$, $0<q<1$, integer $l\ge1$. The state space is a cyclic orbit of size $M$ and one extra state. Let $u$ be the unit constant vector supported on that orbit and $e$ the remaining coordinate vector. Let $P$ project onto the $M$ coordinates. Take
$$
 \begin{gathered}
 y=q^{2l},\quad 0<\epsilon\le\min(y,1/(8l)),\quad
 h=1-2(1-q)\epsilon,\\
 \psi=\sqrt{1-\epsilon}\,u+\sqrt\epsilon\,e,\qquad
 f=\sqrt\epsilon\,u-\sqrt{1-\epsilon}\,e,\qquad
 K=\psi\psi^\top+qff^\top+h(P-uu^\top).
 \end{gathered}                                                       \tag{1}
$$
This is positive definite and strictly positive entrywise. Within the orbit the nondiagonal entries are $(1-q)\epsilon/M$ and across the two parts the entries are $(1-q)\sqrt{\epsilon(1-\epsilon)/M}$. The invariant space of the cyclic group has eigenvalues $1,q$. Thus with $q=e^{-Q\tau}$ and $v=l\tau$ the slow state lies exactly at scaled energy $Q$.

On the ordinary ring of period $2v$ the extra state occurs with probability
$$
       p=\frac{\epsilon+(1-\epsilon)y}{1+y+(M-1)h^{2l}}\le4y/M.
$$
Indeed $h^{2l}\ge1-4l\epsilon\ge1/2$. Unless that state is sampled, all projected bridge columns are identical by transitivity on the other orbit, and both the matrix score and the decision score are zero. Their probability of detecting the level with $N$ draws is at most $Np$. Therefore a detection probability at least $1/2$ requires
$$
       N\ge M/(8y)\ge e^{a+2Qv}/16,\qquad a=\log(M+1).              \tag{2}
$$
Here $a$ is a valid bound on $\log z_l$, replacing the sufficient geometric choice in the [sample theorem](WILSON_BRIDGE_SAMPLE_SIZE.md). Even for $M=1$, with two states and no projection loss, the factor $e^{2Qv}$ can be necessary. This example rules out a polynomial in $a+Qv$ by positivity and the trace bound alone. It does not address other experiments.

## 2. A different sampling law removes part of the cost

One may draw instead with a group-averaged time closing. In the notation of [the column construction](WILSON_BRIDGE_SIGN_TESTS.md#1-a-finite-test-with-no-eigenfunctions-supplied) this means weighting the ordinary sample law proportionally to $\|g_y\|^2$ and replacing each column by $g_y/\|g_y\|$. Indeed the cut density becomes $(\Pi K^{2l})(y,y)/z_{2l}^{I}$ where $z_{2l}^{I}=\operatorname{Tr}\Pi K^{2l}$. The positive group average is implemented by mixing the **unnormalized** integrals with their Haar weights and normalizing once. Sampling already normalized closures uniformly would in general give different probabilities.

With this convention the population second moment is $\Pi K^{2l}\Pi/z_{2l}^{I}$. The compression tests on the resulting sign sets still use the original ordinary periodic law. In the [sample theorem](WILSON_BRIDGE_SAMPLE_SIZE.md) it now suffices to use
$$
       d'=\frac1{e^{2Qv}+e^{Qv+a}},\qquad L'=\log(1/d'),\qquad
                 N=\lceil10^6(1+L')e^{L'}\rceil.                   \tag{3}
$$
To see this put $b=q^l$, where $q$ now denotes the actual second invariant eigenvalue of the clock step. The invariant trace is at most $1+b e^a$ by bounding every excited eigenvalue at clock $l$ by $b$ in one of the two factors. When the gap is at most $Q$, $b\ge e^{-Qv}$, so
$$
             \lambda_2(C)\ge\frac{b^2}{1+b e^a}\ge d'.
$$
The last fraction is increasing. When the gap is at least $2Q$, $b\le e^{-2Qv}$ and $\lambda_1(C)e^{-2Qv}\ge e^{-2Qv}/(1+e^{a-2Qv})\ge d'$. These are precisely the two separate lower bounds used by [the concentration proof](WILSON_BRIDGE_SAMPLE_SIZE.md#3-the-invariant-bridge-plane). The fast projections there use only ratios of population eigenvalues and are unchanged. This proves the new sample count, including the same thresholds. The law change requires actual access to the averaged closing or its reweighting and does not include the cost in raw draws of a rejection procedure.

In (1) this law gives extra-state probability $[\epsilon+(1-\epsilon)y]/(1+y)$, removing the large orbit denominator. The remaining exponential dependence can still occur with $M=1$.

[Exact finite checks](scripts/wilson_rare_bridge_cuts.py) · [Record](data/wilson_rare_bridge_cuts.json). The code uses rational entries for the eigenvalue, mass and clock comparisons.

