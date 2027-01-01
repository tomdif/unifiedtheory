# A bound throughout the interval of modified Wilson couplings

31 December 2026 (New York) · Proof for review · [Repeated steps](WILSON_REPEATED_STEPS.md) · [Short boxes](WILSON_SHORT_BOX_GAUSSIAN.md) · [Plaquette means](WILSON_INTEGRATED_RING_RESPONSE.md) · [Fixed marginals](WILSON_FIXED_SLICE_MARGINALS.md) · [Checks](scripts/check_wilson_interior_ring_bound.py) · [Record](data/wilson_interior_ring_bound.json) · [Lean](UnifiedTheory/Audit/WilsonInteriorRingBound.lean)

## 1. Uniformity in the coupling and number of repeats

Use ordinary four-dimensional $SU(2)$ Wilson theory with half-traces, all sectors, spatial side $n=2N$, $N\ge 4$ even, $S=n^3$ and $m=N/2$. On a time period $kN$, mark every $m$-th step. At all marked steps set the temporal coefficients in $d=2$ or $3$ directions to $g\in[0,b]$. Keep all other coefficients $b$. For $d=2$ keep the first direction at $b$. Let $Z_k(g)$ be the partition integral and $M_k(g)$ the mean half-trace of a varied plaquette. We suppress $d$ throughout. Use prices $1-W_f$ and negative action in the exponent. The scalar normalization cancels from
$$
 D_k(g)=\log Z_1(g)-k^{-1}\log Z_k(g),\qquad
 D_k(s)-D_k(r)=2dS\int_r^s[M_1(g)-M_k(g)]\,dg .                    \tag{1}
$$
See [the repetition proof](WILSON_REPEATED_STEPS.md#2-exact-cancellation-of-the-extensive-free-energy). All bounds below hold for **every** $k\ge2$ with the same constants.

Let $T$ be the ordinary transfer, $\lambda$ its top eigenvalue, $h$ a positive unit Perron vector and $Q=T/\lambda$. Write $Y(t)=\log\operatorname{Tr}Q^t$. Let $T_g$ have just one modified step with the ordinary spatial half weights, $\lambda_g=\|T_g\|$ and
$$
     B(g)=\log\frac{\lambda_g}{\langle h,T_g h\rangle}.
$$
For $b\ge1$ and integer $1\le t\le 2(m-1)$,
$$
  \boxed{\begin{aligned}
      0\le D_k(g)&\le Y(t)+\frac{t}{m-1} B(g),\\
      0\le B(g)&\le C\big[S+n^2\log(2+b)\big].
  \end{aligned}}                                                    \tag{2}
$$
Two useful refinements are
$$
  B(g)\le\min\left\{
       4dS\log\frac{1+b}{1+g},\
       \log\frac{\lambda_g\lambda_{2b-g}}{\lambda^2}
                      \right\}.                                    \tag{3}
$$
In particular for $b\asymp\log N$ the [short-box calculation](WILSON_SHORT_BOX_GAUSSIAN.md#1-a-bound-using-only-finite-wilson-integrals) gives
$$
  \boxed{\displaystyle
      \sup_{k\ge2,\ 0\le g\le b} D_k(g)/S
           \le C b^{-1/4}(\log b)^{5/4}.}                          \tag{4}
$$
With the stronger, explicitly conditional ordinary trace input in §5 we obtain
$$
       \boxed{\displaystyle
          \sup_{k\ge2,\ 0\le g\le b} D_k(g)\le C N^{9/4}.}          \tag{5}
$$
Both estimates control **every subinterval** by subtraction in (1). In particular (5) bounds the absolute value of the signed integral, without its prefactor, by $C N^{-3/4}$. The [mean comparison](WILSON_INTEGRATED_RING_RESPONSE.md) gives a separate result when the absolute value is put inside. The mass test still requires an order-one bound with a specific small constant on the unscaled $D_k(b)$.

## 2. Clipping the spectrum after ordinary propagation

Put $a=m-1$, $A=Q^{a/2}T_g Q^{a/2}$. This differs from the operator in the repetition proof only by a scalar. Positivity holds in operator order by the Gaussian factorization and gauge projection. Write $q_i$ for eigenvalues of $Q$ in decreasing order, starting with $q_0=1$, and $x_i$ for those of $A/\|A\|$. By $A\le\lambda_g Q^a$, the variational eigenvalue bound and $\|A\|\ge\langle h,T_g h\rangle$, we have
$$
                 x_i\le\min\{1,e^{B(g)} q_i^a\}.
$$
There is no simultaneous diagonalization assumption. Since $t/a\le2$, $x_i^2\le e^{t B(g)/a} q_i^t$. The largest $x_i$ is one, and
$$
   D_k(g)=\log\sum_i x_i^2-\frac1k\log\sum_i x_i^{2k}
                   \le\log\sum_i x_i^2\le Y(t)+t B(g)/a .
$$
Nonnegativity follows by normalizing the $x_i^2$ to probabilities. The estimate uses $B$ multiplied by the **fraction** $t/a$. Bounding the change of measure on the entire spatial slice directly would cost the full $B$.

## 3. A volume bound for the comparison factor

For probability area on $S^3$ write
$$
      J_c=\int e^{-c(1-x\cdot y)}\,dy,\qquad
      r_c=J_c^{-1}\int (x\cdot y)e^{-c(1-x\cdot y)}\,dy .
$$
The price $p=1-x\cdot y$ has density $(2/\pi)\sqrt{p(2-p)}$ on $[0,2]$. Therefore $J_c\asymp (1+c)^{-3/2}$ and $c(1-r_c)\le3/2$. For the last inequality integrate the derivative of $p^{3/2}(2-p)^{1/2}e^{-cp}$, whose endpoints vanish. The derivative of the decreasing square-root factor contributes a nonpositive term.

Write $a_b(X)$ for the exponential of minus half the spatial action, $M=n^2$, and $T_g(X,Y)=a_b(X) C_g(X,Y) a_b(Y)$. The kernel $C_g$ integrates the temporal unit quaternions, one at each spatial site. Each edge has price $1-u_i^\top O_{ij}u_j$ with orthogonal rotations determined by $X,Y$. First,
$$
     \int a_b(X)^2\,dX\le J_b^{2(S-M)},\qquad
                  \lambda\ge e^{-C S} J_b^{3S}.                    \tag{6}
$$
For the upper bound keep just the spatial plaquettes with first axis and one of the other two axes, except those closing the first period. Fix all first-axis links. Integrate the transverse links one plane at a time from the last back to the first. Each link being eliminated gives $J_b$ by Haar invariance. For the lower bound use the unprojected ordinary transfer with temporal links fixed to identity. Its positive top vector can be averaged over simultaneous site rotations without annihilation, so its norm equals the projected norm. Test with the normalized indicator that all $3S$ spatial links have chord at most $b^{-1/2}$ from identity. This set has measure at least $(c J_b)^{3S}$. On its square all spatial and crossing prices are $O(1/b)$, proving (6).

For $d=2$, keep the first-axis spin edges except the closings and discard all other edge weights for an upper bound. This gives $C_g(X,Y)\le J_b^{S-M}$. Therefore $\lambda_g\le J_b^{3(S-M)}$ by (6) and kernel domination. Also $C_g\ge C_b$ pointwise, so $\langle h,T_g h\rangle\ge\lambda$. This gives $B(g)\le C S+3 M\log(1/J_b)$.

For $d=3$ the same forest yields $C_g\le J_g^{S-M}$. At $b/2\le g\le b$ the ratio $J_g/J_b$ is bounded and the previous argument applies. At $0\le g\le b/2$ we use a lower comparison to recover the factor coming from the larger spin integral.

Fix $X,Y$. Put $E(u)=\sum_{ij}(1-u_i^\top O_{ij}u_j)$, summing over $3S$ positive edges. Given $u$, sample $v_i$ independently with densities $e^{-g(1-u_i\cdot v_i)}/J_g$. Then
$$
    \mathbb E[E(v)\mid u]=r_g^2 E(u)+3S(1-r_g^2),\qquad
    \mathbb E[e^{-g E(v)}\mid u]\ge e^{-9S}e^{-g E(u)}.
$$
This uses $\mathbb E[v_i\mid u]=r_g u_i$, $g(1-r_g^2)\le3$ and Jensen. Multiply the second inequality by $e^{-(b-g)E(u)}$ and integrate in $u$. In the double integral bound the conditional density by $J_g^{-S}$, then apply the same forest bound to the $u$ integral. We obtain
$$
            e^{-9S} C_b(X,Y)
               \le J_g^{-S} J_{b-g}^{S-M} C_g(X,Y).               \tag{7}
$$
Now $J_{b-g}\le C J_b$. By (6) and positivity of $h$,
$$
 \frac{\lambda_g}{\langle h,T_g h\rangle}
       \le e^{C S}\frac{J_b^{2(S-M)}J_g^{S-M}J_b^{S-M}}
                          {J_g^S J_b^{3S}}
       = e^{C S} J_b^{-3M}J_g^{-M}.
$$
As $J_g\ge J_b$, this proves (2). All forest and conditional estimates used here are uniform in the spatial fields.

## 4. Dependence on the distance from full strength

For the first bound in (3) consider a periodic time ring of integer length $l\ge4$ with **every** step of type $T_u$. Its log partition per tick has derivative equal to $-dS$ times the mean price at a varied face. The one-tick argument in [the spatial crossing bound](WILSON_SEAM_WINDINGS.md#2-a-spatial-one-tick-bound-without-any-period-factor) gives for $u>0$ a bound $1/u$ for the mean square of each of the four chord coordinates in the fixed frame, by differentiating the two-sided moment inequality at zero. The price is half the squared chord. Thus the mean is at most $\min(2,2/u)\le 4/(1+u)$, also with the continuous bound at zero. Integrate from $g$ to $b$, then send $l$ to infinity. The log partition per tick converges to $\log\lambda_u$ by the positive power sum. Since $\langle h,T_g h\rangle\ge\lambda$, this proves the first bound.

For the second bound the Cauchy–Schwarz inequality in the one-step integral gives
$$
    \lambda^2\le\langle h,T_g h\rangle
                 \langle h,T_{2b-g}h\rangle
             \le\langle h,T_g h\rangle\lambda_{2b-g}.
$$
This uses the geometric mean of the two **integrands**, including the temporal link variables. It proves (3).

In particular suppose the ordinary ring has $Y(N)=O(1)$ and satisfies the [small signed source bound (1)](WILSON_SEAM_FLUCTUATIONS.md#1-part-of-the-signed-integral-can-be-evaluated) at exponent $\gamma$. For $0\le y=b-g\le c_0$, take both signs of the uniform source on all $dSN$ indicated plaquettes of the ordinary ring. The linear terms cancel in the sum. Since $\lambda_{b\pm y}^N\le\operatorname{Tr}T_{b\pm y}^N$, this yields
$$
        B(b-y)\le C/N+C S y^2 b^{-\gamma}.                         \tag{8}
$$
Only the ordinary source estimate is used here. In particular the opposite-slab hypothesis used for the finer [upper endpoint result](WILSON_SEAM_FLUCTUATIONS.md) is unnecessary in (8).

## 5. Choosing the ordinary time

Suppose $b\asymp\log N$. Then $n^2\log(2+b)=o(S)$. Use (2) with $t$ equal to the small side in [the short-box estimate (1)](WILSON_SHORT_BOX_GAUSSIAN.md#1-a-bound-using-only-finite-wilson-integrals). Its contribution from $B$ divided by $S$ is $O(t/N)$, negligible compared with the first term. This proves (4). Alternatively, with the [stronger ordinary thermal expansion](WILSON_THERMAL_HALF.md#1-result-and-scope) and its inputs, taking $t$ comparable to $\sqrt b$ gives $\sup D_k(g)/S\le C b^{-3/2}(\log b)^C$.

For (5) assume on the common coefficients just the following additional ordinary estimate,
$$
               Y(\lfloor N^{1/4}\rfloor)\le C N^{9/4}.              \tag{9}
$$
Then (2) gives (5) directly. To specify the status of (9), on the compensated sequences of [the wide-box count, §3](WILSON_WIDE_COUNT.md#3-arbitrarily-fine-cutoffs-at-fixed-physical-size) with $n/D$ bounded above and away from zero, it follows under the stated hypotheses there. Use $L=n$, $u=(n/t)^4$ in the choice of stopping depth, with $t=\lfloor N^{1/4}\rfloor$. Then $L u^{-1/4}=t$ exceeds every fixed power of $b$ for large $N$, and the aspect $n/t$ exceeds every fixed power of the stopping coefficient. The [ordinary wide trace (2)](WILSON_WIDE_TRACE.md#1-a-uniform-estimate) gives $Y(t)=(\pi^2/15+o(1))(n/t)^3$. The coefficients and the analytic estimates of that construction are substantive inputs. Growth $b\asymp\log N$ alone is not a justification for (9).

More generally, if $Y(t)\le C(N/t)^3$ throughout $N^{1/4}\le t\le N/4$ up to integer rounding, then
$$
        D_k(g)\le C'\big(1+B(g)\big)^{3/4}.                        \tag{10}
$$
Indeed take $t$ comparable to $N/(1+B(g))^{1/4}$ clipped to the available interval. Clipping changes the scale by at most a constant by (2). With (8) this gives a bound $C(1+S y^2 b^{-\gamma})^{3/4}$ for $D_k(b-y)$ in its range. No one of these subinterval bounds proves the small numerical allowance in the [four-repeat criterion](WILSON_REPEATED_STEPS.md#5-the-original-two-varying-directions). At $g=b$ itself the ordinary fixed-aspect pressure hypothesis already gives an unspecified order-one bound. The role of (2) is to extend control to altered rings, where that pressure hypothesis does not directly apply.

## 6. Verification

~~~sh
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_interior_ring_bound.py | diff -u data/wilson_interior_ring_bound.json -
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_interior_ring_bound.py --lean
~~~

The tests include 14,850 rational power comparisons, 1,088 tree factor checks and 3,200 floating-point spectral checks on 80 operators, including 60 noncommuting pairs. Ten Lean deductions check finite inequalities. The operator argument, Wilson integrations and cited pressure estimates require separate review.
