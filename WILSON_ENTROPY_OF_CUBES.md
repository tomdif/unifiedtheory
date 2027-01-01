# How covariance on a list of four-cubes bounds their thermal entropies

27 December 2026 (New York) · Conditional proof for review · [One lag](WILSON_LAG_VARIANCE.md) · [Individual level comparison GBR1186](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/transfer/swap_branch.md) · [One-cube amplification](WILSON_ONE_CUBE_SEED.md)

## 1. A four-cut test

Use a common rectangular extraction of the ordinary isotropic Wilson measures, with the reference bound and hypotheses of [the bulk estimate (1)](WILSON_BULK_TRACE.md#1-normalization-and-main-estimate), and the individual comparison GBR1186. In particular we compare auxiliary geometries at the very same coefficient. Use all sectors. Work on the extraction in physical lengths $P$ above a fixed reference. On a cube of $s$ ticks with $s/D_{\rm mesh}\to P$, $16\mid s$, take the supremum
$$
   D_s=\sup_{f}\operatorname{Cov}\big(
          f(X_0,X_{s/4}),f(X_{s/2},X_{3s/4})\big) .
$$
Here $f$ is any real symmetric test of modulus at most one on a pair of spatial cuts, invariant under gauge transformations at the two cuts independently. The same test is used on both pairs in the ordinary cube measure. Write $D(P)$ for an upper bound on the limiting supremum along these meshes. It suffices even to bound a lower limit along the given extraction, since the energy lists and their moments have common limits there.

Use an increasing unbounded sequence $P_j$ of fixed physical sides, $\Delta_j=\log(P_{j+1}/P_j)$. Assume the following **open** estimates:
$$
  \boxed{\qquad
       \Delta_j=O(P_j^{-2}),\qquad D(P_j)=o(P_j^{-4}).
         \qquad}                                                    \tag{1}
$$
For example in $[2^k,2^{k+1}]$ one may use spacing $2^{-k}$. Each test is on a **cube**. No pair mixing test at a second time period on the same spatial box or under a conditioned law is required. The rough estimates for rectangles still enter.

Then the Shannon entropy of the thermal probabilities on the four-cubes is bounded as $P\to\infty$, the ordinary log trace $Y_{P_j}(P_j)$ in Perron units tends to zero, and under the field and common-coefficient assumptions of [the one-cube argument §5](WILSON_ONE_CUBE_SEED.md#5-scope-of-a-physical-conclusion) there is a positive selected physical gap. One may replace (1) by any of these options:

* $\Delta_j=O(P_j^{-2})$ and $D(P_j)\le c_*P_j^{-4}$ for a sufficiently small constant depending on the reference bounds and the mesh of tested sizes.
* $\Delta_j=o(\log(P_j)/P_j^2)$ and $D(P_j)=O(P_j^{-4-\epsilon})$ for any fixed $\epsilon>0$.
* $D(P_j)\le\exp(-b P_j^a)$ with $0<a<2$, $b>0$, and $\Delta_j\le c_* P_j^{a-2}$ for sufficiently small $c_*>0$.

The conclusion uses a **finite initial segment of the successful tests** at bounded physical sizes once constants and a suitably long range have been fixed. We prove the sequential form for simplicity. No effective upper bound on the needed last size is asserted.

## 2. Local entropy controls the cost of the earlier clock

Write $p_r$ for the pressure per physical four-volume above bulk, with $r$ specified periods and all others infinite. Set $q(P)=p_4(P,P,P,P)$. Write $X_i(P)=P E_i(P)$ for the ordered dimensionless energies on a spatial $P$ cube, using $E_0=0$. Put
$$
 \begin{aligned}
      Y(P)&=Y_P(P)=\log\sum_i e^{-X_i(P)},\qquad
       p_i(P)=e^{-X_i(P)-Y(P)},\\
      H(P)&=-\sum_i p_i(P)\log p_i(P)
                        =Y(P)+\mathbb E_{p(P)} X(P),\\
      A(P)&=Y_P(P/4)
          =\tfrac14 P^4 [p_4(P/4,P,P,P)-p_3(P,P,P)] .
 \end{aligned}
$$
The indexed $p_i(P)$ are probabilities, distinct from the pressures with multiple arguments. Earlier-clock summability gives convergence of the first two moments on the extraction by exponential tails. The [bulk comparison](WILSON_BULK_TRACE.md) and convexity give
$$
             0\le A(P)\le C P^2,\qquad
      Y(P)\le H(P)\le \tfrac43 A(P) .                             \tag{2}
$$
Use separate differentiation of the rectangular log pressure with the other three sides fixed. The entropy derivative identity for pressure, as in [the entropy calculation (5)](WILSON_ENTROPY_SEED.md#3-the-clock-on-a-spatial-cube), gives
$$
                \frac{d q(P)}{d\log P}=-4H(P)/P^4 .
$$
Indeed each individual log-length derivative is minus the corresponding entropy divided by volume. The separate derivatives are continuous by convex secant squeezing for the log partition, using the limiting trace series at each fixed spatial triple. By monotonicity of pressure in all lengths,
$$
    A(P)\le\tfrac14\{P^4[q(P/4)-q(P)]+Y(P)\}
                \le 64\sup_{P/4\le v\le P}H(v).                   \tag{3}
$$
In particular the earlier trace will also be bounded if the entropies stay bounded.

## 3. Comparing all the ordered levels at once

For $P'\ge P$ and $0\le d=\log(P'/P)\le d_0$ sufficiently small, the following estimate is uniform in the index:
$$
        |X_i(P')-X_i(P)|\le C d\{A(P)+X_i(P)\}.                    \tag{4}
$$
Here and in §4, $C$ can denote different absolute constants. We give details of the comparison because a bound on just a fixed number of levels would not suffice.

Put $a=P/4$ and $U=p_4(a,P,P,P)$. For $x,y,z$ between $P$ and $2P$, monotonicity and the secant inequality for $L\,p_3(L,y,z)$ yield
$$
 0\le U-p_3(x,y,z)
     \le (4/3)^3 [U-p_3(P,P,P)]=(4/3)^3\,4A(P)/P^4 .
$$
In one change let $g(L)=p_3(L,y,z)$. Then $g(a)\le U$, and
$$
    g(P)-g(x)\le(1-P/x)\frac a{P-a}\,[g(a)-g(P)] .
$$
Convexity here is preserved in sending one period to infinity by taking pointwise limits. Apply this one change three times.

When varying one spatial side $L$, use the planar subtraction with the two spectators $y,z$. Write $h(L)=Lyz[p_3(L,y,z)-p_2(y,z)]$ for the largest exponent and $\eta_i(L)=h(L)-E_i(L;y,z)$. Nonnegativity of the pressure excess over $p_2$ gives
$$
       0\le P[h(a)-h(P)]
               \le P^2 yz[U-p_3(P,y,z)]\le38 A(P).
$$
The lower bound is part of the planar comparison. Apply GBR1186 to each ordered exponent at $P,P'$ with left endpoint $a$. In particular
$$
    |\eta_i(P')-\eta_i(P)|\le
                 \frac{P'-P}{P-a}[h(a)-\eta_i(P)] .
$$
Use it also at $i=0$ and subtract to compare the energies. The list has constant rank in each change, with a finite list treated on its positive entries only. Make three successive changes $P\to P'$ and then change the time multiplier from $P$ to $P'$. This proves (4). This step needs the individual estimate of the companion determinant argument. A difference of two estimates on partial sums can cost the index.

## 4. One-sided variation of the entropy

Write $\sigma(P)=\operatorname{sd}_{p(P)}X(P)$. For $M\ge 1+A(P)$,
$$
       H(P')-H(P)\ \le\
                     C d M e^{C dM}\ \sigma(P).                    \tag{5}
$$
To see this put $p=p(P)$, $p'=p(P')$, $X=X(P)$, $U_i=X_i(P)-X_i(P')$. Then
$$
 \begin{aligned}
 H(P')-H(P)
   &=\sum_i(p'_i-p_i)X_i-D_{\rm KL}(p'\Vert p)\\
   &\le \sigma(P)\,\|p'/p-1\|_{L^2(p)},\qquad
            p'/p=e^U/\mathbb E_p e^U .
 \end{aligned}
$$
All lists are compared in **ordered index**, with no matching of eigenfunctions. By (4), $|U|\le Cd(M+X)$. The tail bound $\Pr(X>x)\le\exp(M-3x/4)$ follows from the clock $P/4$. Thus for sufficiently small $d_0$,
$$
    \mathbb E_p e^U\ge e^{-C dM},\qquad
    \|e^U-1\|_{L^2(p)}\le C dM e^{C dM}.
$$
The first uses Jensen and (2). For the second use $|e^U-1|\le |U|e^{|U|}$, $X\le 4M+(X-4M)_+$, and integrate the uniform tail $e^{-3v/4}$ of $(X-4M)_+$ at $v>0$. This also verifies finiteness of the divergence and all expectations. Subtracting the mean can only reduce the squared distance to a constant, proving (5).

An important feature is that the standard deviation at the **left endpoint alone** occurs in (5). Estimating the absolute value of an entropy change by differentiating and interpolating through all intermediate spectra would introduce a second source of error.

## 5. Excluding unbounded entropy

Take
$$
     M_j=1+64\sup_{P_j/4\le x\le P_j}H(x)+8\log P_j .
$$
Then $1+A(P_j)\le M_j\le C_0 P_j^2$ on a tail, by (2)–(3). All uses of the mesh limit are at a **fixed** $j$, so the size assumption of [the lag comparison (1)](WILSON_LAG_VARIANCE.md#1-a-single-thermal-law) holds eventually there. Its earlier-clock assumption has strict slack. Apply that comparison and (5) to get, for every $0\le d\le\Delta_j$,
$$
     H(e^d P_j)-H(P_j)
       \le C d M_j^2\left[e^{C\Delta_j M_j}\sqrt{D(P_j)}
                                         + e^{-M_j}\right].        \tag{6}
$$
Here $C\Delta_j\le1$ eventually. The coefficient on $d M_j$ is $o(1)$ under (1), and can be made smaller than any prescribed fixed positive number in the small-constant version. The same holds with the logarithmically larger spacing in §1 since the exponential factor is then $P_j^{o(1)}$. For the stretched exponential take $c_*$ so $C C_0 c_*< b/4$.

To detail the first growth bound, start at a sufficiently large $P_{j_0}$ and put
$$
       B_j=1+\log P_j+\sup_{P_{j_0}/4\le x\le P_j} H(x) .
$$
Then $M_j\le64 B_j$. For large enough start and small enough coefficient, (6) gives $H(e^dP_j)\le H(P_j)+d B_j/4$. Since $B_j\ge4$, the logarithm in $B_{j+1}$ costs at most another $\Delta_j B_j/4$. Hence $B_{j+1}\le(1+\Delta_j/2)B_j$, so $B_j=O(P_j^{1/2})$.

Substitute this back into (6). Under (1) and its first two variants, the exponential multiplying the square root is now bounded. In the last variant the product of that exponential and $\sqrt{D(P_j)}$ is still bounded by $\exp(-bP_j^a/4)$. In each case the right side of (6) is $O(d/P_j)$. This is summable over the steps since $\sum_j\Delta_j/P_j<\infty$, by comparison with the integral of $x^{-2}$. Applying the estimate within each step as well shows
$$
                        \sup_{P\ge P_{j_0}} H(P)<\infty .           \tag{7}
$$

Finally $p_0(P_j)=e^{-Y(P_j)}$ stays bounded below by (7). By (3) we can now use a **constant** $M$ with strict slack at the earlier clock. The last line of the lag bound yields $1-p_0(P_j)=O(D(P_j))\to0$. Thus $Y(P_j)\to0$.

Fix a constant $L\ge1000$ above all the late $A(P_j)$ by at least one. Since $Y_{P_j}(P_j/2)\le A(P_j)$, take one sufficiently late **fixed** $P_j$ with $Y(P_j)<.0049/(2L^3)$. Both hypotheses of [the cube criterion (1)](WILSON_ONE_CUBE_SEED.md#1-one-small-number-on-the-symmetric-geometry) then hold on the original fine meshes of the extraction at this size. Its conclusion gives a selected gap at least $1/(60P_j)$ with the specified reconstruction and approximation assumptions. For a compactness argument on extractions one needs the stated estimates on the same families used to extract the field limits. Uniform reference and covariance bounds with a common tail give a common choice of size by the displayed inequalities.

## 6. Interpretation

The energy variance alone could be small for a nearly uniform, very large spectral cluster. In this proof small covariance bounds the variance at the tested cube, the spatial level comparison controls change of entropy from that cube, and the sign test then rules out a residual bounded multiplicity. Each use has a distinct role. In particular a power law for the correlation of one plaquette, or a statement about any fixed collection of local probes, does not bound the supremum in (1). The dynamical estimate, the analytic comparison hypotheses and the field assumptions are separate matters.
