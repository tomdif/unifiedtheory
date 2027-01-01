# Quantifying the covariant difference term on actual conditional gradients

27 December 2026 · Proof for review · [Large box bound](WILSON_COVARIANT_ENERGY_DENSITY.md) · [Compatible metrics](WILSON_METRIC_EXTENSION.md) · [Sampled gradient comparison](WILSON_SUCCESSIVE_GRADIENT_COSTS.md)

## 1. A gain with no depth restriction

Let $X$ have any probability law. Conditional on $X$ let the four-dimensional array of $SU(2)$ links $V$ have independent isotropic densities with log gradients of size at most $B$ as in [the independent-rotation theorem](WILSON_ISOTROPIC_ROTATION_NOISE.md#1-a-bound-uniform-in-all-predictors). The centers and concentrations are measurable in $X$. Take $f\in L^2(X)$ real and $H=\mathbb E[f(X)\mid V]$. Write $w=\nabla H$ in the terminal frames, $a=\mathsf B(V)^{-1}w$, where the tangent metric $\mathsf B$ is positive definite. Put
$$
       E(H)=\mathbb E\langle a,\mathsf B a\rangle,\qquad
       D(H)=\mathbb E\|D_V a\|^2.
$$
Here $D_V$ takes nearest-neighbor adjoint differences of each of the four vector components placed at its terminal vertex, as in [the velocity calculation](WILSON_COVARIANT_VELOCITY.md#2-substituting-parallel-transports). Let $M$ be the number of sites of the output.

For any $0<\epsilon<24$, with the round metric or the compatible metrics described below, there are $c>0$ and $B_0$ so that if $B\ge B_0$ and all output periods are at least $\sqrt B$,
$$
   \boxed{\displaystyle
         D(H)\ge\frac{24-\epsilon}{B}\,E(H)
                            - M e^{-cB^2}\operatorname{Var} f .}      \tag{1}
$$
The constants are independent of the law of $X$, including any earlier history and its length. This applies to a last normalized pin of precision 12 with $B=12b$. For the metric choice take the [globally extended metrics](WILSON_METRIC_EXTENSION.md#1-statement) with cutoff radius fixed sufficiently small for $\epsilon$ before choosing the level. The bound on the residual allows $\log M=O(B)$ and needs only the variance of the input reading.

## 2. Metric comparison and exceptional sites

For arbitrary $\delta>0$ the indicated choice of metric satisfies for all fields
$$
  \langle a,\mathsf B a\rangle
           \le (1+\delta)\|a\|^2+C\|D_V a\|^2,\qquad
      \sup_v\sum_u\|(\mathsf B^{-1})_{vu}\|\le C .                    \tag{2}
$$
For identity take $C\ge1$. For the other case, [the extension §3](WILSON_METRIC_EXTENSION.md#3-a-local-series-for-the-correction) bounds the entire correction to the baseline in norm by $C'\xi^{1-\theta}$ for sufficiently small cutoff $\xi$, with $0<\theta<1$. Fix this below $\delta$. The inverse bound follows from its exponential envelopes. For the baseline $I+\kappa P_j[V]^*P_j[V]$ of [the flat construction (8)](WILSON_SUCCESSIVE_TANGENT_METRICS.md#4-the-two-local-factorizations), $P_j$ at momentum zero vanishes since its square is $K_j$ there. In each row and for each input direction subtract the value of the corresponding component at the row vertex inside the sum over transported values. The subtracted terms cancel by the zero symbol. The remaining terms telescope along the ordered paths. For one displacement the translated edge differences have $\ell^2$ norm at most $\|D_V a\|$, each multiplied by orthogonal transports. Sum the path lengths against the absolute coefficient envelopes, uniformly finite even before periodization. Thus $\|P_j[V]a\|\le C\|D_V a\|$ for every $j$, proving (2).

Use a partition in the [large box estimate (2)](WILSON_COVARIANT_ENERGY_DENSITY.md#1-two-laws) with $d=4$ and tolerance $\epsilon/3$. For one box $\Lambda$ and any output link $v$, differentiate $H$ using the last conditional likelihood. Bounded derivatives at each fixed $B,M$ justify this also for $L^2$ inputs. The covariance with the log derivative of norm at most $B$ gives
$$
       |w_v|^2\le B^2\,\mathbb E[(f-\mathbb E f)^2\mid V].
$$
Apply the second part of (2), and write $J_\Lambda$ for the failure indicator of that particular box. It follows that
$$
        \mathbb E[J_\Lambda |a_v|^2]\le
              C B^2\,\mathbb E\big[(f-\mathbb E f)^2
                                            \Pr(J_\Lambda=1\mid X)\big]
                       \le C B^2 e^{-c B^2}\operatorname{Var} f .
$$
This step uses the uniform estimate **at fixed input**, possible because the randomness comes from the last observation. No higher moment of $f$ enters.

Set $\tau=(24-\epsilon/3)/B$. Apply (3) of the box estimate at the actual vector $a$ and use the last display just on the box of its terminal vertex. Summing over the $4M$ links gives
$$
      D(H)\ge \tau\mathbb E\|a\|^2-M e^{-c' B^2}\operatorname{Var} f .
$$
Use (2) to get coefficient $\tau/(1+\delta+C\tau)$ in front of $E(H)$, and choose $\delta$ sufficiently small and $B_0$ sufficiently large. This proves (1). The radius parameter of the box estimate can always be taken less than one.

## 3. Comparison with the unknown quantum correction

For example for the weighted metric at precision 12 and any fixed $0<\sigma<1/40$, at all sufficiently large $b$ with output periods at least $\sqrt{12 b}$, (1) gives
$$
           E(H)+D(H)/80
                   \ge (1+\sigma/b)E(H)-M e^{-c b^2}\operatorname{Var}f.
                                                                         \tag{3}
$$
The same calculation for the round metric with $D(H)/4000$ permits $0<\sigma<1/2000$. Take $\epsilon$ accordingly. Use the whole previous history in $X$ and view any earlier reading as a function of it. In particular (3) applies also to every individual step of a stack on which the periods meet the size bound. It places a positive cost on the gradient entering [the weighted comparison](WILSON_LOCAL_POSTERIOR_VARIANCE.md#2-weighted-gradients).

That comparison still has an error $P/b$ in its amplification coefficient, with $P$ polynomial in the prefix length measured in fine spacings. Dividing by $1+\sigma/b$ cannot establish a factor below four per step without a sufficiently accurate upper bound on that correction. Formula (3) gives no such upper bound. Also the observation estimate uses the conditional law of links in a mixture, and is not a lower bound on the Yang–Mills Hamiltonian.
