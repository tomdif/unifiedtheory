# Bounding the Wilson response by a heat-bath autocorrelation

[Gap criterion](WILSON_RESPONSE_WINDOW.md) · [Window proof](WILSON_RESPONSE_WINDOW.md#3-tracking-an-offset-and-integrating-in-the-angle) · [Finite checks](scripts/wilson_heat_response.py) · [Record](data/wilson_heat_response.json) · [Lean](UnifiedTheory/Audit/WilsonHeatResponse.lean) · [Patch criterion](WILSON_PATCH_GAP.md) · [Stochastic memory](WILSON_TYPICAL_PATCH.md)

One stationary autocorrelation of a single plaquette sum bounds the response entering the Wilson mass-gap test. The lag is explicit and the error in the normalized squared response is at most $9216/m^4$. A second version uses a random lag of order $m^2$, with no additive error. Both bounds are valid at every coupling. They isolate a slow component of the response. Its size on the physical windows remains open.

## 1. The update and the two bounds

Use the four-dimensional isotropic periodic $SU(2)$ Wilson law at $\beta\ge0$ with probability Haar, all sectors, even time $m\ge10000$, and spatial cube $(2m)^3$. The positive coefficient multiplies each real plaquette in the log weight. For a step $i$ let $M_i$ be the temporal real plaquette sum on the step plus half the spatial sums on each end. Let $F=M_0-\mathbb E M_0$, $G=M_{m/2}-\mathbb E M_{m/2}$,
$$
              C_m=\mathbb E FG,\qquad W_m=m\sqrt{C_m}.
$$
Nonnegativity follows from [the reflected insertion formula](WILSON_LOCAL_SUPPRESSION.md#2-the-entropy-gradient-at-one-integer-clock).

Color positive links by their axis and the parity of the sum of their four base coordinates. One update chooses one of the eight colors uniformly and resamples all its links independently from their exact conditional Wilson laws. No two links of one color share a plaquette, since parallel links on a face have opposite base parities. Each resampling uses the full field from the other seven colors. Start at equilibrium, choose independently at each update, and set
$$
 A_m(t)=\operatorname{Cov}(M_0(X_0),M_0(X_t)),\qquad
 d=m/2-2,\qquad t_*=\left\lfloor\frac{d^2}{12\log m}\right\rfloor .
$$
Here $t$ counts random color updates. The time coordinate of the observable stays at zero. In particular a sweep through a predetermined list of the eight colors is a different operator.

**One fixed lag.** For every integer $t>0$,
$$
 \begin{aligned}
  C_m&\le A_m(t)+4 e^{-d^2/t} A_m(0),\\
  \boxed{\quad W_m^2&\le m^2 A_m(t_*)+9216/m^4 .\quad}             \tag{1}
 \end{aligned}
$$
For instance at $m=10000$ the additive error is below $10^{-12}$.

**One random lag.** For any integer $1\le r\le d$, let
$$
    k=1+\lfloor d/r\rfloor,\qquad a=(k^2-1)/3.
$$
Let $T$ be the sum of $r$ independent geometric variables on $\{0,1,\ldots\}$ with probabilities $\mathbb P(J=j)=a^j/(1+a)^{j+1}$, independent of the chain. Then
$$
              \boxed{\quad C_m\le\mathbb E_T A_m(T).\quad}        \tag{2}
$$
For fixed $r$, $\mathbb E T=ra\sim m^2/(12r)$. The left side is a covariance along Euclidean time in the original Wilson law. On the right both observations are at the same Euclidean step and separated in stochastic time. Neither estimate assumes a stochastic spectral gap.

## 2. Exact moments at short distances

Work in the real $L^2$ space of the Gibbs measure. Each color update is an orthogonal conditional-expectation projection. Their average $P$ is self-adjoint with $0\le P\le I$, and commutes with translations since these permute the colors. Thus $A_m(t)=\langle F,P^t F\rangle\ge0$. The translation by $m/2$ sends $F$ to $G$.

Assign time $j$ to a spatial link at time $j$ and $j+1/2$ to a temporal link from $j$ to $j+1$. A color update applied to a function adds at most the links in the plaquettes incident on its current support. Its time support therefore grows by at most one tick in either direction. The minimum time distance between the two initial supports is $m/2-1$. We have
$$
       \langle F,P^jG\rangle=C_m\qquad (0\le j\le d).             \tag{3}
$$
In fact if $H$ is one color projection and $f,g$ have disjoint link supports, then $\langle f,Hg\rangle=\langle f,g\rangle$. Given all other colors, their remaining arguments are disjoint independent subsets of the updated links. Apply this to $f=F$, $g=P^{j-1}G$ and average over the color. Their supports are disjoint at each needed step. The chosen $d$ leaves one spare tick.

Consequently for any real polynomial $p$ of degree at most $d$ with $p(1)=1$ and $p\ge0$ on $[0,1]$,
$$
  \boxed{\quad C_m=\langle F,p(P)G\rangle
          \le\langle F,p(P)F\rangle
          =\int_0^1 p(x)\,d\nu_F(x).\quad}                       \tag{4}
$$
Here $\nu_F$ is the spectral measure of $P$ for $F$, with total mass $A_m(0)$. The inequality follows by applying positivity to $F-G$, since translation equates the two diagonal terms. The result uses no eigenbasis assumption on $P$.

The improvement over a direct comparison at $j\le d$ comes from allowing signed coefficients while retaining positivity of the polynomial. For example the best square $p=q^2$, $\deg q\le\lfloor d/2\rfloor$, is obtained by minimizing $\sum_{ij}v_i v_j A_m(i+j)$ subject to $\sum v_i=1$. This uses only autocovariances up to lag $d$, with no invertibility requirement on the moment matrix.

## 3. A long deterministic lag

Put $x=(1+\cos\theta)/2$ for $0\le\theta\le\pi$ and let $S_{2t}$ be the sum of $2t$ independent symmetric signs. Then
$$
 x^t=\mathbb E\cos(\theta S_{2t}/2).
$$
Replace the cosine by one on $|S_{2t}|>2d$. The resulting $p(x)$ is a polynomial of degree at most $d$ by the multiple-angle identity, and $p(1)=1$. Moreover
$$
 0\le x^t\le p(x)\le x^t+2\mathbb P(|S_{2t}|>2d)
                       \le x^t+4e^{-d^2/t}.
$$
The last estimate follows by applying the exponential moment inequality $\cosh s\le e^{s^2/2}$ with $s=d/t$ to both tails. Now use (4). The spatial volume is $8m^3$, so $|M_0|\le48m^3$ and $A_m(0)\le2304m^6$. At $t=t_*\ge1$ the exponential is at most $m^{-12}$. This proves (1).

## 4. A lag proportional to the square of the size

Put $x=\cos^2\theta$, $0\le\theta\le\pi/2$, and use
$$
       p(x)=\left(\frac{\sin(k\theta)}{k\sin\theta}\right)^{2r}.
$$
By the identity for $U_{k-1}(\cos\theta)$, the Chebyshev polynomial of the second kind, this is a nonnegative polynomial in $x$ of degree $r(k-1)\le d$, with $p(1)=1$. We claim
$$
         \left(\frac{\sin(k\theta)}{k\sin\theta}\right)^2
           \le\frac1{1+[(k^2-1)/3]\sin^2\theta}.                 \tag{5}
$$
For $0<\theta<\pi/k$, the logarithmic derivative of the sine product and one further derivative give
$$
 k^2\csc^2(k\theta)=\sum_{j=0}^{k-1}\csc^2(\theta+j\pi/k).
$$
The product follows by factoring $z^k-1$ with $z=e^{2i\theta}$. The terms with $j\ne0$ have an even, convex sum on $(-\pi/k,\pi/k)$, by pairing $j$ with $k-j$ and using convexity of $\csc^2$ on $(0,\pi)$. Their value at zero is $(k^2-1)/3$, obtained by subtracting the $j=0$ term and taking the limit. This proves (5) after multiplication by $\sin^2\theta$ and inversion. For $\pi/k\le\theta\le\pi/2$, $k^2\sin^2\theta\ge4$ suffices by $|\sin(k\theta)|\le1$. Endpoints are covered by continuity.

Hence $p(x)\le(1+a(1-x))^{-r}=\mathbb E x^T$ by the geometric series. Integrate in (4) to prove (2).

For example this gives an estimate from an algebraic autocorrelation bound. Suppose $A_m(t)\le B_m/(1+t)^2$ for all integer $t\ge0$. For $r\ge3$,
$$
    C_m\le\frac{2 B_m}{(r-1)(r-2)a^2} .                          \tag{6}
$$
Indeed $(1+t)^{-2}\le2/[(1+t)(2+t)]$ and $1/[(1+t)(2+t)]=\int_0^1 x^t(1-x)dx$. Extend the resulting integral in $1-x$ to the positive half-line. The estimate can also use an autocorrelation upper bound depending arbitrarily on $t$ in (2), even if it is poor for a finite range of short lags.

## 5. How slow must the modes be?

Set $j=\lfloor d/2\rfloor$ and $0<\delta<1$. In (4) use the square of
$$
 q(x)=\frac{T_j(2x/(1-\delta)-1)}{T_j((1+\delta)/(1-\delta))}
$$
where $T_j$ is the first-kind Chebyshev polynomial. On $[0,1-\delta]$ its absolute value is at most $1/\cosh(2j\operatorname{artanh}\sqrt\delta)$, and on $[1-\delta,1]$ it is at most one. Thus
$$
 C_m\le\nu_F((1-\delta,1])+4 e^{-4j\sqrt\delta} A_m(0).
$$
In particular $\delta_m=(3\log m/j)^2<1$ gives
$$
    \boxed{\quad W_m^2\le m^2\nu_F((1-\delta_m,1])+9216/m^4 .\quad} \tag{7}
$$
These are slow modes of a four-dimensional equilibrium update. The signed spectral energies of the physical transfer refer to another operator. The filtering argument bounds the whole opposite-step signal by the retained weight and an error. It does not require the unfiltered cross terms of the faster modes to have either sign.

Gauge transformations, spatial translations, rotations of the spatial cube and global center transformations commute with $P$ since they preserve the measure and permute the colors. Spatial reflections of an axis permute the colors separately within each link direction. The score $F$ is invariant under these symmetries. Only their invariant subspace can supply the required weight, and within this subspace only the closed linear span of $P^i F$, $i\ge0$, enters (7).

## 6. Consequences for the window and the low band

Use any row and the parameters of [the window criterion](WILSON_RESPONSE_WINDOW.md#1-the-upper-bound-to-prove). **All three rows hold unchanged** if in its formula (1) one uses any one of
$$
 W^{\rm lag}_m=m\sqrt{A_m(t_*)},\qquad
 W^{\rm random}_m=m\sqrt{\mathbb E_T A_m(T)},\qquad
 W^{\rm slow}_m=m\sqrt{\nu_F((1-\delta_m,1])}.
$$
Indeed (1), (2) and (7) give $W_m\le W_m^{\rm trial}+96/m^2$. For $m\ge10000$, $96/m^2<10^{-6}$, within the [verified additive allowance of $0.0002$](WILSON_RESPONSE_WINDOW.md#5-removing-a-conditional-interaction-without-changing-the-test). The proof using $k'=k+0.0002$ there applies verbatim.

For example let $n\ge n_0\ge10000$ be even, $m=n+2$, $d_n=\log(m/n)$. For a reference function $a_0$ with positive log slope at most $0.373$, choose $u_1>u_0\ge a_0(n_0)$ and $\mathcal I_n=[a_0(n)-u_1,a_0(m)-u_0]\cap[0,\infty)$. It suffices that
$$
 \boxed{\displaystyle
  \sum_n d_n\int_{\mathcal I_n}
       (m\sqrt{A_m(t_*)}-0.40)_+\,d\beta\le0.134(u_1-u_0).}     \tag{8}
$$
At $b\ge0$ and even $N>n_0$ with $a_0(N)\ge b+u_1$ it is enough to sum up to $n<N$ and integrate up to $b$. Then on every spatial cube of side $l\ge2N$ the lattice gap is at least $0.395/N$ and
$$
  \nu_{H-\mathbb E_l H}((-\infty,0.395/N))
    \le4e^{-0.395(l-2w)/N}
$$
for every real reading $|H|\le1$ on a slab of width $0\le 2w<l$.

If the actual coefficients satisfy the [schedule and field hypotheses](WILSON_RESPONSE_WINDOW.md#1-the-upper-bound-to-prove), (8) implies a physical floor. Conversely, gaplessness requires a signal on **every** admissible window, including ones with arbitrarily large $u_0$. In particular there must be arbitrarily large sizes with
$$
 m^2\nu_F((1-\delta_m,1])>0.16 .
$$
For example $A_m(2t)$ is the **unconditional** covariance of the outputs of two length-$t$ chains with one shared equilibrium start and conditionally independent updates. This follows by self-adjointness. The conditional covariance given the start is zero. Warm-up, sampling errors and a bound on the full sequence are separate issues.

The [checks](scripts/wilson_heat_response.py) cover 1536 colored faces, 7093 filter cases and 632 spin-ring comparisons. The [Lean audit](scripts/CheckWilsonHeatResponse.lean) checks 20 finite results on moments, pairings and filters. The Wilson locality and operator arguments require separate review.
