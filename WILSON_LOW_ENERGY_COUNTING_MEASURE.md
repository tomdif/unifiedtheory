# A limiting distribution for the logarithm of the thermal trace

29 December 2026 (New York) · Proof for review · [First energy](WILSON_THERMODYNAMIC_EDGE.md) · [Weight at the edge](WILSON_EDGE_PRESSURE_BOUNDS.md) · [Finite checks](scripts/wilson_thermal_edge_checks.py)

## 1. A local counting law and its limitations

Use the same hypothesis (1), units and notation as in [the first energy proof](WILSON_THERMODYNAMIC_EDGE.md#1-result). Assume $m<\infty$. In a spatial box write $\nu_X=\sum_{i\ge1}\delta_{E_{X,i}}$ for the **unnormalized** excited counting measure and define the signed measure
$$
           C_X=\frac1{V_X}\sum_{r\ge1}\frac{(-1)^{r-1}}r
                                        \nu_X^{*r}.                 \tag{1}
$$
Only large $X$ are needed. Then the gap is at least 11 in the chosen units, so each bounded energy interval uses finitely many convolutions of locally finite lists. The signed coefficients are those of the logarithm. There are no particle assumptions here.

There is a distribution $C$ supported in $[m,\infty)$ such that on smooth compactly supported real tests, with all lengths of $X$ in $[L,KL]$,
$$
 \boxed{\displaystyle
    |C_X(f)-C(f)|\le C_{H,K,N}L^{-N}
        \max_{0\le j\le k(H,N)} \|f^{(j)}\|_\infty,
     \quad \operatorname{supp} f\subset(-\infty,H],\quad N\ge1.}   \tag{2}
$$
The constants and thresholds in this estimate can be taken independent of the choice of trace, $h$ and coefficient satisfying the hypothesis. Below $2m$ the distribution is a **positive locally finite measure** $\nu$, with
$$
     V_X^{-1}\nu_X\ \longrightarrow\ \nu
         \qquad\text{vaguely on }(-\infty,2m).                      \tag{3}
$$
The estimate (2) applies to the ordinary counting measure divided by volume on any fixed smooth test supported strictly below $2m$ once $L$ is large enough. The limit in (2) is unchanged if the input of (1) is computed from the ordinary neutral levels only. On a bounded energy interval all the extra sectors have gone by [the flux estimate](WILSON_FLUX_AREA_PROPAGATION.md#5-return-to-periodic-boxes-and-charged-transfer-energies) and the bounded-aspect extension in §4 of the first energy proof.

In [the following note](WILSON_EDGE_PRESSURE_BOUNDS.md) we verify that $\inf\operatorname{supp}\nu=m$. This is a density of finite-box states per unit spatial volume, with multiplicity. It is not a spectral measure of a particular local vector, and says nothing by itself about whether an elementary particle exists. The upper endpoint $2m$ arises algebraically from (1).

## 2. Exponential volume accuracy at fixed clocks

For every integer $t\ge2$, let
$$
                P(t)=\lim_{\min X_i\to\infty}Y_X(t)/V_X .
$$
This limit exists. In each direction the raw log partition per volume is nonincreasing by raising transfer powers and is bounded below at fixed coefficient. For the two alternate traces use their comparison with $Z$ within fixed factors in [the twist proof](WILSON_MATCHING_TWISTS.md#2-matching-the-two-fluxes). The difference between log traces per spatial volume in Perron units tends to zero, since all three choices use the same leading value. For that value per spatial volume take the infimum in the time direction first. The infima commute. These statements apply also at other times that are integer ticks. Only the integer unit clocks will enter the polynomial proof.

For $2\le t\le KL$, $t$ a multiple of $1/h$, and all spatial lengths in $[L,KL]$, we have uniformly for large $L$
$$
       \boxed{\displaystyle
           |V_X^{-1}Y_X(t)-P(t)|\le C_K e^{-L}/L^3 .}              \tag{4}
$$
For a proof requiring only the single $s=1$ part of (1), at dyadic $s$ use a sequence of shapes
$$
                 X_i(s)=\min(X_i,2s),\qquad X_i\ge2 .
$$
When $s$ doubles, each spatial direction that needs to change starts at $2s$. Its cost in $Y(s)$ is at most 4 by the spatial comparison. Unchanged directions can be shorter than the clock. Raising to the next clock gives the [same induction as for cubes](WILSON_FLUX_AREA_PROPAGATION.md#6-one-box-input-and-scope) and hence
$$
               U_{X(s)}(s)\le e^{-2s-10}.                          \tag{5}
$$
For any time $v\ge L$, with spectator sizes in $[2,KL]$, take the largest dyadic $s\le L$. Enlarge any remaining sides at that fixed time $s$ by a total cost at most $(2K)^3$ in $Y$. For large $L$ the excited sum there is at most $e^{-3s/2}$. Thus $U_X(v)\le e^{-3v/2}$. Apply the proof of [(4) of the first energy note](WILSON_THERMODYNAMIC_EDGE.md#2-exponential-accuracy-after-dividing-by-the-volume) for any two spatial shapes in $[L,2KL]$ with $t\in[2,KL]$. It is only the **spatial** clocks and a long time used to compare the vacuum terms that require these small remainders. The same proof now gives $C_K e^{-L}/L^3$ for the difference of the two normalized logs. Telescope over successive doublings of $X$ at fixed $t$ to obtain (4).

## 3. Reconstructing a distribution from the long-clock moments

Take the integer $s=\lceil 2\log L\rceil$ for comparisons of two boxes $X,X'$ with lengths in $[L,KL]$. Both satisfy $U_X(s)\le1/2$ for large $L$ by (3) of the first energy proof at the preceding dyadic clock. Consequently
$$
              \int e^{-sE}|dC_X|(E)
                       \le -V_X^{-1}\log(1-U_X(s))\le1 .           \tag{6}
$$
For every integer $t\ge s$, $C_X(e^{-tE})=Y_X(t)/V_X$ by absolute convergence. By (4) these moments agree for the two boxes up to $O_K(e^{-L})$ for $s\le t\le L$.

Use $x=e^{-E}\in[0,1]$. The smooth function
$$
                         F_s(x)=x^{-s} f(-\log x)
$$
is set to zero at the origin and vanishes for $x<e^{-H}$. We can assume $H\ge1$. For fixed $k$,
$$
        \|F_s\|_{C^k}\le C_{H,k}(1+s)^k L^{2H}\|f\|_{C^k}.        \tag{7}
$$
Here the norm is the maximum of the sup norms through order $k$. To see this use the product rule. At most $k$ more inverse powers of $x$ occur and $e^{sH}\le e^H L^{2H}$.

Take the cosine series of $F_s((1+\cos u)/2)$ through degree $d=\lfloor L/16\rfloor$ and replace $\cos(ju)$ by $\mathcal T_j(2x-1)$, giving a polynomial $Q_d(x)$. Integration by parts $k\ge2$ times bounds the tail by $C_k d^{1-k}\|F_s\|_{C^k}$ uniformly. Also the sum of absolute coefficients of $\mathcal T_j(2x-1)$ is at most $7^j$ by the three-term recurrence. Therefore
$$
     \|F_s-Q_d\|_\infty\le C_{H,k} d^{1-k}(1+s)^k L^{2H}\|f\|_{C^k},
     \qquad
     \|Q_d\|_{\ell^1}\le C_H 7^d L^{2H}\|f\|_\infty .              \tag{8}
$$
The norm on the right refers to coefficients. The two integrals of $x^s Q_d(x)$ differ by at most the moment error times that coefficient norm, since $s+d\le L$. The replacement of $f$ by $x^s Q_d$ in each integral costs at most the left side of (8) by (6). Taking $k>N+2H+3$ gives (2) for the **pair** of boxes.

Telescope from one dyadic cube to its successive doublings. This gives convergence with the same rate to a linear functional, and comparison to a nearby cube proves (2). The estimate for a fixed $N$ and local finiteness of $C_X$ on any one sufficiently large box give continuity in the smooth test topology. No energy below $m$ survives by the convergence of the edge. For a compact set below $2m$, all higher convolutions vanish on a slightly larger compact neighborhood eventually. The limit is positive there. Testing against a smooth function at least one on the compact gives a uniform counting bound per volume there, so the positive limit is a measure and convergence extends to continuous tests with support in that compact. This proves (3).

## 4. Reading the low-temperature pressure

For fixed $H>H'>0$ let $\chi$ be a smooth compactly supported function equal to one on $[0,H]$. Then at integer clocks $t\to\infty$
$$
                P(t)= C(\chi(E)e^{-tE})+O_{\chi,H,H'}(e^{-H't}).
                                                                    \tag{9}
$$
The assertion involves only the pairing on compactly supported tests. On the negative axis we may modify $\chi$ to keep the support above $-1$, since the distributions have positive support. Choose $0<\eta<1/2$ with $(1-2\eta)H>H'$ and use the spatial cube with unit side $\lceil e^{\eta t}\rceil$, denoted by $L$ in the following estimates. For $s=\lceil 2\log L\rceil$ equation (6) bounds the error from cutting the measure $C_X$ off above $H$ in the moment at $t$ by
$$
               (1+\|\chi\|_\infty)e^{-(t-s)H} .
$$
The unrestricted moment differs from $P(t)$ by (4). Apply (2) to the cutoff moment with $N$ so large that $N\eta>H'+2$. Derivatives through its finite order $k$ are at most $C_{\chi,k}(1+t)^k e^t$ with the chosen support. This proves (9).

For clarity, the logarithm in (1) is essential even for a dilute collection of independent excitations. If a system on $V$ sites has trace $(1+e^{-tE_*})^V$, the coefficients in the limiting log trace are $(-1)^{r-1}/r$ at $rE_*$. The ordinary count per volume at $2E_*$ would instead be $(V-1)/2$. Thus no extension of (3) across that threshold follows from symmetry and small excited sums alone.

The proof of (9) does not establish positivity of $C$ above the first two-excitation threshold or provide an identification of the connected terms with a scattering expansion.

