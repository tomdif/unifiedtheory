# A fixed patch at a single resolution and a fixed physical period

28 December 2026 · Conditional mass criterion for review · [Constants](WILSON_TORUS_BOX_DISSIPATION.md) · [Pin estimate](WILSON_TORUS_SLAB_PINS.md) · [Opposite cuts](WILSON_CUBE_CHANNELS.md) · [Physical conclusion](WILSON_ONE_CUBE_SEED.md) · [Finite partitions](WILSON_SLAB_PATCH_DISCRETIZATION.md)

## 1. The remaining test

Use the assumptions and definitions of [the patch transport](WILSON_TORUS_PATCH_TRANSPORT.md) and [the pinned torus bound](WILSON_TORUS_SLAB_PINS.md), including the single-law analytic hypotheses there. Use also the rough trace, common-coefficient and selected reconstruction hypotheses in [the cube argument §§1,5](WILSON_ONE_CUBE_SEED.md) to infer a physical gap. In particular on an auxiliary cube use the actual bare coefficient of the given reference volume at that cutoff, uniformly in the directed family. Assume the history estimates are valid there. Existence of such matching is an input. Fix $L,k$ as in the pin estimate, fix a row $n,\gamma$ of [the threshold table](WILSON_TORUS_BOX_DISSIPATION.md#3-thresholds), and fix any $0<\sigma<1$.

Use a single sufficiently large admissible physical period $P$ divisible by $16L$. In the true record let $A_0,C_0'$ be the two lists of $Y=U_k$ links within physical time distance $w=c_0\log(2P)$ of $0,P/2$ respectively. Take $c_0$ a large fixed constant as specified below. Choose any one deterministic order on $A_0$ and let $J_j$ be the strict prefix up to $j$. Take **one** intermediate resolution $h$, for example the first with
$$
                 D_h\ge P^{3+3\sigma}.
$$
By the calendar overshoot $D_h\le P^{3+4\sigma}$ for sufficiently large $P$. Use $N>h$. The calendar up to $h$ can be held fixed, or the test can be imposed for the bounded range of possible choices at this $P$.

On each translated patch $C$ of side $(n+5)L$, use just the actual marginal $Z=\mathcal Z_h|_C$ (level $h$ and lower fields and tags through $k$ on the patch). Write $I=J_j\cap C$. The subsets $B_i,A,W$ are those of [the patch lemma](WILSON_TORUS_PATCH_TRANSPORT.md#1-test-on-a-marginal). The **open estimate** is
$$
  \boxed{\displaystyle
   \sum_{i\in W} V_Z^I(B_i,u)
      \ge \gamma V_Z^I(A,u)-e^{-P^{3+2\sigma}}
                         \qquad\text{for every real }|u(Z)|\le1.}    \tag{1}
$$
Use every grid translate and each resulting prefix mask $I$. Only pins in that patch enter. The variance is averaged over its boundary and pin data. Use (1) at this same $P$ for every sufficiently large reference volume and all sufficiently fine refinements there. The local dimension and the error allowance stay fixed. In particular the error is positive, albeit extremely small. The marginal still comes from the refining law. The number of tested regions is finite, but estimates on an independently tuned or isolated system do not verify (1).

**Implication.** Under these assumptions (1) suffices for selected physical gap at least $1/(60P)$. One choice of parameters asks for the coefficient $1/40$ on $66^4$ overlapping updates inside a patch of side $69L$. No such strict estimate is established here.

## 2. Removing the nearly stationary part of the heat evolution

For a prefix $J=J_j$ use the true full-record generator $K=K_J$. The posterior error in [the transport bound (2)](WILSON_TORUS_PATCH_TRANSPORT.md) is
$$
      \eta_h\le C_\delta(1+P)^4 e^{-c_\delta D_h/b_h^{80}}
                          \le e^{-2P^{3+2\sigma}}
$$
for all sufficiently large $P$, since $b_h=O(\log P)$ there with the fixed data. By [periodic dissipation (3)](WILSON_TORUS_BOX_DISSIPATION.md), for every real $|v|\le1$ on the full history,
$$
       \|K v\|^2\ge\lambda\langle v,K v\rangle
                                     -C P^4 e^{-P^{3+2\sigma}} .
$$
Given any $|f|\le1$, put $h_t=e^{-tK}f$, $E_t=\langle h_t,K h_t\rangle$. This semigroup averages finite Poisson sequences of the exact conditional updates at rate one per center. It preserves the bound by one. Since $E'_t=-2\|K h_t\|^2$, we have
$$
        E_t\le (P/L)^4 e^{-2\lambda t}+C' P^4 e^{-P^{3+2\sigma}}.    \tag{2}
$$
Set $T=P^{3+2\sigma}$. Even for very small fixed $\lambda>0$, $E_T\le e^{-P^{3+\sigma}}$ at sufficiently large $P$. As $|J|\le C P^3\log(2P)$, [the residual estimate (2)](WILSON_TORUS_SLAB_PINS.md#3-a-residual-usable-at-one-period) yields
$$
              \|h_T-\mathbb E[h_T\mid Y_J]\|_2^2\le 2e^{-P}.        \tag{3}
$$
This use of variance controls arbitrarily small positive rates and even any extra zero rate to the stated accuracy. There is no passage from (2) to an exact spectral gap for $K$.

## 3. Testing a remote conditional predictor

Take $|f|,|g|\le1$, allowing both to read arbitrary $Y_J$. All their remaining reads have time coordinates within $w+\delta$ of $0$ and $P/2$ respectively. Assume $\mathbb E[g\mid Y_J]=0$. We show that for a constant $c>0$ independent of $J,N,P$,
$$
                     |\langle f,g\rangle|\le C e^{-cP}.             \tag{4}
$$
For the heat through time $T$ use
$$
   \langle f,g\rangle
      =\langle h_T,g\rangle+
               \int_0^T\sum_{i\in\mathcal I}
                              \langle D_i h_t,D_i g\rangle\,dt.
$$
The endpoint is bounded by (3). At times $t\ge c_1 P$ the integrand is at most $(P/L)^2 E_t^{1/2}$, exponentially small by (2) for any fixed $c_1>0$. The time range is polynomial.

For earlier times, a fixed update can add free dependence only within the $\delta$ neighborhood of its updated cube, and can do so only if it touches current free dependence. This follows by integrating the local factors with all pins left fixed. The pins never transmit a new free dependence. In each Poisson sequence, any line of successive dependence therefore moves between centers of index distance at most one, since $2(r+2\delta)+\delta<2L$. A final residual at an index meeting $g$ requires at least $m=\lfloor P/(4L)\rfloor$ earlier updates along an ordered path for large $P$, using the time separation. Starting at that index and going backwards, the probability of such a path is bounded by
$$
                     81^m\,t^m/m!\le(81e t/m)^m .
$$
There are at most $81$ choices per predecessor, including repeats. For each specified sequence the factorial moment integral over ordered distinct times is $t^m/m!$, also for repeated centers. With $c_1=1/(2000L)$ the bound is exponentially small for $t\le c_1P$. Pathwise the residual has norm at most one and is zero without such a path. Average and sum at most $(P/L)^4$ terms. This proves (4).

## 4. Passing to actual cuts

For $j\in A_0$ let $f_v=p_j(v)$ be the density at $v$ given its last-step input and tags, a local function of the history. For $J=J_j$ put
$$
         g_v=\mathbb E[f_v\mid Y_J,Y_{C_0'}]-\mathbb E[f_v\mid Y_J].
$$
These two conditional means give exactly the conditional densities of $Y_j$ by independence of the final output noises. Their difference has conditional mean zero given $Y_J$, and $\langle f_v,g_v\rangle=\|g_v\|^2$. Apply (4) after dividing by $M$ and $2M$, respectively, then integrate in probability Haar. The chain rule and $\log u\le u-1$ as in [the cube channels proof (5)](WILSON_CUBE_CHANNELS.md#2-transferring-the-bound-through-the-history) give
$$
        I(Y_{A_0};Y_{C_0'})\le M\sum_{j\in A_0}\int\|g_v\|^2\,dv
                         \le C P^3\log(2P)e^{-cP}.
$$
The integral is for each $j$ with its own difference $g_v$.

By [the macroscopic circuit comparison](WILSON_LOCAL_POSTERIOR_CIRCUIT.md#4-macroscopic-domains), at fixed high $k$ choose read radius $w/2$ and then $c_0$ large enough that the error for both fine cuts is at most $P^{-60}$. In detail the prefactor is bounded by $C(1+P+w)^4 D_k^4$ and the exponential by $e^{-c wD_k/b_k^{80}}$ with constants adjusted for the factor two. The two regions of input uniforms are disjoint, so these are separate channels of the two observed slabs. The one-tick endpoint convention is absorbed by the remaining half width. Write $s=P D_N$ and $Y_s(t)$ for the log of the Perron-normalized transfer trace on the spatial $s$-cube. By [the affinity comparison (4)](WILSON_CUBE_CHANNELS.md#2-transferring-the-bound-through-the-history),
$$
       e^{-Y_s(s)/2}\ge
               e^{-I(Y_{A_0};Y_{C_0'})/2}-3\sqrt{2}\,P^{-30}.
$$
Consequently $Y_s(s)=O(P^{-30})$. With $Y_s(s/2)\le L_*=C_*P^2$ from the rough trace assumption, we have $Y_s(s)\le .0049/L_*^3$ at the chosen sufficiently large $P$. The remaining tick conditions hold for sufficiently deep refinements. [The one-cube theorem](WILSON_ONE_CUBE_SEED.md#5-scope-of-a-physical-conclusion) now gives the asserted selected gap.

The estimate still missing in this route concerns the correlations at **physical** separation in the patch. It does not follow by putting the local coefficient for [polynomial bare boxes](WILSON_STARTING_LINK_RATE_GUIDE.md) into (1). Those scales and the conditioning records differ.
