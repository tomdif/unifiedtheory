# Spatial coefficient interpolation and the larger six-cube allowance

29 December 2026 · Proof for review · [Arithmetic](scripts/wilson_half_shift_slopes.py) · [Record](data/wilson_half_shift_slopes.json) · [Matrix checks](scripts/wilson_spatial_interpolation_checks.py) · [Half-shift theorem](WILSON_HALF_SHIFT_AMPLIFICATION.md)

## 1. Wilson interval in lattice units

Use the ordinary four-dimensional isotropic $SU(2)$ Wilson weight $\exp(b\operatorname{Tr} U_p/2)$ on periodic lattices. The input $s_0$ is an upper bound on the excited fourth moment in Perron units on $6^3$ at $B=1.020$. Under the same dependencies as [the earlier coefficient comparison](WILSON_PRESSURE_RESPONSE.md), the new right endpoints are as follows. The column headings are lower bounds on the gap **per lattice time step** on all spatial rectangles with sides at least six, and in [periodic thermodynamic limits along even cubes](WILSON_INFINITE_TRANSFER.md).

| Inputs | $s_0$ | $.65139$ | $.42769$ | $.22386$ | $.04450$ | $.01198$ |
|---|---:|---:|---:|---:|---:|---:|
| Original | .00970600 | 1.02018623 | 1.02171179 | 1.02266956 | 1.02303229 | 1.02304581 |
| Also Tier 2 | .00888500 | 1.02039415 | 1.02191234 | 1.02286525 | 1.02322553 | 1.02323903 |
| Also Tier 3 | .00878700 | 1.02042014 | 1.02193742 | 1.02288974 | 1.02324971 | 1.02326321 |
| Also M3Z-2B | .00869917 | 1.02044366 | 1.02196012 | 1.02291191 | 1.02327161 | 1.02328510 |

The extra rows use [the two corrected substitutions](WILSON_TILT_EDGE.md#4-the-two-optional-substitutions) and [Route C §2.2](mass_gap_swarm_20261221/route_c_crossover/MECHANISM_HUNT3Z_HK0975_PURE_WILSON_1021_AND_361TILT.md). In particular none of them is required for the first row. The argument uses the graph estimates at $B$ only. For $0<b\le B$ the [previous interval bound on the six-cube input](WILSON_TILT_EDGE.md#1-result-and-dependencies) and the [half-shift theorem](WILSON_HALF_SHIFT_AMPLIFICATION.md#1-one-ordinary-trace-at-one-length) give $.67575$.

The columns use successive six-cube ceilings $.0105,.020,.030,.035,.0352$. For example, $.07190/6>.01198$. The additional ceiling $.035214$ in the record gives $.00327$ with original right endpoint $1.02304675$. The endpoints and the earlier graph estimates require independent mathematical review. The interval stays at fixed lattice spacing.

## 2. A spatial step without differentiating excited eigenvalues

In the [two-coefficient notation](WILSON_THERMAL_SLOPES.md#2-a-vacuum-pressure-estimate-with-a-deleted-face), let $T_{a,b}$ have spatial coefficient $a$ and temporal coefficient $b$, with temporal weights divided by the one-link integral $Z(b)$. Its descending eigenvalues are $\ell_i(a,b)$, starting at $i=0$, and $U_j(a,b)$ is the sum of the $j$th powers of the ratios to $\ell_0$ for $i>0$. Write
$$
      C=648,\quad R=1.0235,\quad A=1.28,\quad
      B\le b\le R,\quad x=b-B,\quad \theta=x/(A-B).
$$

**Individual interpolation.** For each $i$,
$$
              \ell_i(b,b)
             \le\ell_i(B,b)^{1-\theta}\ell_0(A,b)^\theta.            \tag{1}
$$
In fact let $K$ be the gauge-projected positive electric operator at $b$, $S$ the sum of the spatial half traces and $L(a)=K^{1/2}e^{aS}K^{1/2}$. Its nonzero spectrum is that of $T_{a,b}$ by exchanging the two factors. Take unit vectors $v$ perpendicular to the first $i$ eigenvectors of $L(B)$. Apply Hölder in the positive measure $|K^{1/2}v|^2$ times product Haar measure to $\langle v,L(b)v\rangle$. The two endpoint bounds on the resulting quadratic forms are $\ell_i(B,b)$ and $\ell_0(A,b)$. Taking the supremum in the chosen subspace and applying the min-max principle proves (1). The zero case and ties cause no problem.

Put $q=I_2(B)/I_1(B)$. The [nested transfer proof](WILSON_NESTED_PRESSURE.md) with $R$ as above gives
$$
 \log\ell_0(A,b)-\log\ell_0(B,b)\le C\log[Z(A)/Z(B)]+7.501854 .
$$
The checker recomputes its four slab rows at the new stop. The upper price in that proof's §2 is $8.125870112$ and the lower price is $.624017064$, rounded separately. Use the unrounded difference, rounded up to $7.501853047$. By [vacuum monotonicity](WILSON_THERMAL_SLOPES.md#2-a-vacuum-pressure-estimate-with-a-deleted-face), $\log\ell_0(b,b)-\log\ell_0(B,b)\ge Cxq$. Therefore the excess in (1) after normalization is at most $CxD$, with
$$
     D=\frac{\log Z(A)-\log Z(B)+7.501853047/C}{A-B}-q
          \le .072614266 .
$$
In particular if $U_4(B,b)\le u$ and $U_2(B,b)\le Q$, then
$$
      \boxed{\displaystyle U_4(b,b)
          \le e^{4CxD}u^{1-2\theta} Q^{2\theta}.}                  \tag{2}
$$
Indeed $4(1-\theta)=4(1-2\theta)+2(2\theta)$, so Hölder on the excited list proves (2). This uses the second moment before changing the spatial plaquettes. There is no pressure or second-moment estimate on a torus of time period two with spatial coefficient larger than $B$ in this argument.

## 3. Electric scores with a changing lower level

Divide $[B,R]$ into seven panels of width $.0005$. For each right endpoint $r$, use the [electric grade proof](WILSON_GRADE_RESPONSE.md) with the [occupied-link and position corrections](WILSON_PRESSURE_RESPONSE.md#2-electric-leg). Here are the precise changes.

1. Set $z=(r/B)^2$, and use $X=N-.0791|F|$ for total electric degree $N$ and occupied set $F$. On the entire interval $B(r_1(B)-r_2(R))>.0791$, where $r_i=I_{i+1}/I_i$. For $j\ge 2$ the upper bound $R/8$ on $r_{j+1}$ is smaller than $r_2(r)$, as in the earlier proof. Thus each occupied link pays the indicated subtraction both in the derivative and in the integrated comparison. The estimate above degree $298$ still holds since $949z<948(1.075)$.
2. Write $H_{k,h}$ for the upper bound on the reading $(X-k)_+ z^X$ in one sector of Hamming weight $h$ at $B$, in the second trace units of the grade proof. Use $H_k^*=3H_{k,1}+3H_{k,2}+H_{k,3}$. The record includes the four entries for each panel and cutoff. With $c=42,\ldots,48$ and $k=60,62,\ldots,72$, take
$$
  \begin{aligned}
   1+Q &= \min_c [1.459 z^c+\log(z)(H_{c,0}+H_c^*)],\\
   v &=\min_k [.011384 z^k+\log(z)\max_{h\ge1}H_{k,h}],\\
   t &=\min_k [.026754 z^k+\log(z)H_k^*].
  \end{aligned}
$$
Here $Q$ bounds $U_2(B,b)$, and $v,t$ bound respectively the largest and summed nonzero-sector second moments. The estimates hold from $B$ to $r$. They use positive pair weights and the scalar comparison $z^X\le z^c+\log(z) z^X (X-c)_+$.
3. The vacuum derivative in the electric leg is at least
$$
  M=4(1/r+r_2(B)-r_1(r))
                      \left(1-\frac1{1+4Cq^6}\right),
$$
as in the [electric comparison](WILSON_PRESSURE_RESPONSE.md#2-electric-leg). On $U_4(B,b)\ge L>0$ the upper estimate for $(4C)^{-1}\partial_b\log U_4(B,b)$ is
$$
  K(L)=\frac1C\left[
    \frac1B\min_{c,k}\left\{c+\frac{H_{c,0}}{\sqrt L}
         +\frac vL((k-c)t+H_k^*)\right\}-M\right] .                \tag{3}
$$
This is the fourth-moment inequality of the cited calculation with each allowed cutoff pair. The nonzero-sector bound controls the *excess over* $c$ on those sectors. The term $c$ is charged only once to the full normalized excited mixture.

The last panel gives $Q\le .973521360$, $v\le .017894162$, $t\le .044376606$ and $M\ge1.282674455$. Each earlier panel has its own bounds.

## 4. Enclosing all intermediate couplings

Split each panel further into twelve subintervals of length $h=1/24000$. Suppose the electric fourth moment is at most $L$ at the left endpoint $B+x_0$. Through elapsed length $0\le d\le h$ in that subinterval, it is at most
$$
                u(d)=L\exp(4C K(L)d).
$$
All rates used are positive. If the moment exceeds $L$, integrate (3) from the most recent time at which it equaled $L$. This proves the bound without requiring a sign on the derivative. Use the upper enclosure at $h$ as the next $L$, starting from the indicated input at $B$.

Apply (2) with $x=x_0+d$, $u=u(d)$ and the panel value of $Q$. The upper expression is increasing in $d$ because $u(d)\le Q$, $2\theta<1$, $D>0$ and $K(L)>0$. At a change of panel the bound can jump. The verifier checks the left and right values anew and, for each threshold, uses the first subinterval whose upper endpoint no longer clears it. If the new left estimate already fails, retain the preceding panel's closed endpoint. Otherwise bisect and verify the lower endpoint of the bracket. Every published right endpoint is rounded down.

~~~sh
python3 -B scripts/wilson_nested_pressure.py
python3 -B scripts/wilson_pressure_response.py
python3 -B scripts/wilson_half_shift_slopes.py
python3 -B scripts/wilson_half_shift_steps.py
~~~

The extended arithmetic agrees at 160 and 256 bits. The first two replays retain their original parameters. The calculation uses the saved walk series and the estimates of the reference input. It does not certify all enumeration and analytical dependencies and does not give a physical gap at vanishing lattice spacing.

