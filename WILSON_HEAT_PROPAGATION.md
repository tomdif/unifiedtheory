# A propagation bound with no cost for the size of the observed cuts

27 December 2026 (New York) · Finite estimate and conditional consequence · [Earlier weighted identity](WILSON_SPARSE_DYNAMICS.md#2-weighted-propagation) · [Cubic entropy criterion](WILSON_ENTROPY_OF_CUBES.md) · [Finite tests](WILSON_CUT_ENTROPY_TESTS.md) · [Conditional link tests](WILSON_CUBE_CHANNELS.md)

## 1. Only the norms of the observations enter

Use a finite family of orthogonal projections $D_i$ on a Hilbert space, $L=\sum_i D_i$, $S_t=e^{-tL}$. An example is $D_i=1-P_i$ with $P_i$ the conditional expectation resampling coordinate $i$. Equip the indices with a pseudometric $d$. Assume
$$
  -2\Re\langle D_i h,D_k h\rangle
           \le \rho_{ik}\big(\|D_i h\|^2+\|D_k h\|^2\big)
                \quad(i\ne k),
       \qquad A_\theta=\max_i\sum_{k\ne i}\rho_{ik}
                               (e^{\theta d(i,k)}-1)^2              \tag{1}
$$
for symmetric $\rho_{ik}\ge0$, $\theta>0$. One may always take 1, and use 0 when the projections commute. Let $D_i f=0$ off $U$, $D_i g=0$ off $V$, $d_0=d(U,V)$. Then
$$
 \boxed{\displaystyle
  |\langle f,(1-S_t)g\rangle|
       \le 4 e^{-\theta d_0+A_\theta t/2}
        \big(\|f\|^2-\|S_{t/2} f\|^2\big)^{1/2}
        \big(\|g\|^2-\|S_{t/2} g\|^2\big)^{1/2}.}                  \tag{2}
$$
In particular the last factors are bounded by $\|f\|\|g\|$. There is no factor equal to the number of links in a cut, or even to the initial Dirichlet energies. This matters when those numbers diverge with the inverse lattice spacing.

Take $h=S_v f$, $w_i=\sinh(\theta d(i,U))$, $W(v)=\sum_i w_i^2\|D_i h\|^2$ and $E(v)=\sum_i\|D_i h\|^2$. The earlier projection identity reads
$$
 W'(v)=-2\Big\|\sum_i w_i D_i h\Big\|^2
               -\sum_{i,k}(w_i-w_k)^2\Re\langle D_i h,D_k h\rangle .
$$
Now $W(0)=0$. The addition formula gives
$$
 |w_i-w_k|\le (e^{\theta d(i,k)}-1)\sqrt{1+w_i^2}
$$
and the corresponding bound with $k$ on the right. Thus $W'\le A_\theta(W+E)$. Integration with the exponential factor gives
$$
 \int_0^a(W+E)\,dv\le\int_0^a e^{A_\theta(a-v)}E(v)\,dv
                \le \tfrac12 e^{A_\theta a}(\|f\|^2-\|S_a f\|^2). \tag{3}
$$
For the first inequality one can substitute the upper bound on $W$ and interchange the two integrations. The second uses the derivative of $\|S_v f\|^2$. Apply (3) to $f$ and $g$ with their own weights. The product of the two cosh weights at any $i$ is at least $e^{\theta d_0}/4$. Integrate the derivative of $\langle S_v f,S_v g\rangle$ from 0 to $t/2$, and use Cauchy–Schwarz in both index and time. This proves (2). The same proof applies to Hilbert-valued tests, and for $A_\theta=0$ directly.

There is a useful consequence for a field with no deterministic part beyond constants, meaning $\ker L$ consists of constants. For two centered unit-ball tests on separated regions,
$$
    |\langle f,g\rangle|
        \le 4e^{-\theta d_0+A_\theta t/2}+ e^{-\lambda t}
              +\|\mathbf1_{(0,\lambda)}(L)f\|
                       \|\mathbf1_{(0,\lambda)}(L)g\| .             \tag{4}
$$
The zero projection can also be subtracted when it is larger, with the corresponding subtraction on the left. The spectral term permits isolated slow modes with small overlap, including modes supported on rare records.

## 2. Application to the original Wilson four-cube

Use the [entropy assumptions and size list](WILSON_ENTROPY_OF_CUBES.md#1-a-four-cut-test) with $\log(P_{j+1}/P_j)=O(P_j^{-2})$. Consider a fixed tested physical side $P=P_j$ and its original fine Wilson cube with side $s\to\infty$ ticks, $16\mid s$. For each bounded symmetric gauge-invariant pair test at clock positions $0,s/4$, denote its centered version by $f$; the second test $g$ is its translate by $s/2$. Both have norm at most one. Use **either** generator below, with $r$ as indicated.

* In the full Wilson measure integrate one link at each update, with $r=s$. Each link meets at most 18 distinct other links in its six plaquettes. All others have commuting conditional expectations with it, by conditional independence. The interacting pairs have starting times at circular distance at most one.
* Keep $r$ complete spatial cuts around the original time circle, $4\mid r$, $r\le s$, at the ticks $\lfloor js/r\rfloor$, $0\le j<r$. Under their exact marginal resample one whole cut at a time conditional on the rest. Use distance on the index circle of length $r$. There are just two neighboring indices. This is the [bridge conditional (1)](WILSON_TEMPORAL_HEAT_SWEEP.md#1-the-test). The quarter positions are exact. The choice of $r$ may depend on $P$ and the refinement.

In either case use single-coordinate rate one. The finite law has strictly positive density with respect to product Haar and null space of the generator equal to the constants. We have $d_0=r/4$ and, at $\theta\le1$,
$$
                     A_\theta\le 18(e^\theta-1)^2\le72\theta^2 .
$$
For $r\ge64\log P$ take
$$
        \theta=\frac{64\log P}{r},\qquad
        t=\frac{r^2}{18432\log P},\qquad
        \lambda=\frac{147456\log^2 P}{r^2}.
$$
Here $\theta d_0=16\log P$, $A_\theta t/2\le8\log P$ and $\lambda t=8\log P$. Since the generator commutes with the half-period translation, (4) gives the finite bound
$$
   \boxed{\displaystyle
           D_s\le 5P^{-8}
             +\sup_f\|\mathbf1_{(0,\lambda)}(L)f\|_2^2 .}          \tag{5}
$$
No sampling-history assumption enters this transfer from dynamics to the covariance. Cut tests can be arbitrarily complicated functions of both full cuts. The half-turn preserves the index list since $s/2$ is integral.

Consequently, a bound $o(P^{-4})$ in mesh upper limit on the last term suffices for a positive selected gap. A sufficient, stronger condition is a gauge-invariant gap of $L$ at least $\lambda$ on those cubes. Taking the lower bound for every sufficiently fine regulator at each fixed tested size is enough. Even for $r$ comparable to $P$ this lower bound tends to zero. Neither estimate is proved here for the actual Wilson fields. The distinction between single-link rate one and rate one for the whole lattice is essential in interpreting the numbers.

One can decrease the constants. For the cut generator use $A_\theta\le8\theta^2$, $t=r^2/(2048\log P)$, $\lambda=16384\log^2 P/r^2$. For a Hilbert space consisting of functions invariant under the simultaneous symmetries retained by the test, (4) still uses the full set of projections for propagation. Only the final use of spectral calculus needs the space to reduce $L$. For gauge invariance this follows by covariance of the coordinate conditional expectations. The argument does not impose any lower bound just on one preassigned list of local Wilson loops.

## 3. Averaged errors

If the differential comparison for $W$ has additional error
$$
          W'\le A_\theta (W+E)+B_f
$$
on $0\le v\le a$, the right side of (3) may be increased by $\tfrac12 B_f a^2 e^{A_\theta a}$, by integrating the source in the same triangle. Thus (2) still holds with $B_f(t/2)^2$ and $B_g(t/2)^2$ respectively **added** inside the two squared-norm differences on the right. This form will be used for [intermediate blocked laws](WILSON_CUBE_DYNAMICS.md).

The use of $\sinh$ in the energy, and $\cosh$ in the time integral, also works for two general observations with square-integrable rather than bounded values if (1) is uniform. With averaged projection errors the control of $B_f$ may need a separate bound on the functions along the semigroup.
