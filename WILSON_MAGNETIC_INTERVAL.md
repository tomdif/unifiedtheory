# A Wilson transfer bound on the entire interval through 1.020

26 December 2026 (New York) · Proof for review · [Two-link extension](WILSON_PAIR_EXTENSION.md) · [Dilation extension](WILSON_DILATION_INTERVAL.md) · [Verifier](scripts/wilson_magnetic_interval.py) · [Record](data/wilson_magnetic_interval.json) · [Finite algebra](UnifiedTheory/Audit/WilsonMagneticInterval.lean)

## 1. Statement

Consider $SU(2)$ lattice gauge theory with the ordinary isotropic plaquette factor $\exp(b\operatorname{Tr}U_p/2)$ in four dimensions. Write $B=51/50$ and $x=b/B$. On a periodic spatial box let $\ell_i$, in decreasing order with multiplicities, be the eigenvalues of the physical transfer and $U(t)=\sum_{i>0}(\ell_i/\ell_0)^t$. Our estimate is
$$
 \boxed{\displaystyle U_b(4;6^3)<.01020\,x^6\qquad (0<b\le B).}       \tag{1}
$$
In particular, for all $0<b\le B$,
$$
 \begin{split}
   U_b(T;\mathbf M)&\le e^{-.0267T}
          \qquad (T\ge200,\quad 6\le M_i\le 2T),\\
   \log(\ell_0/\ell_1)&\ge .0267\qquad(M_i\ge6).
 \end{split}                                                        \tag{2}
$$
At $b=0$ the transfer has rank one and $U=0$. The lattice conclusion passes to weak periodic limits along even cubes. For every fixed $0<b\le B$ there is positive spectrum above the vacuum in the gauge-invariant reflection Hilbert space, with none in $(0,.0267)$. The [thermal derivative estimate](WILSON_THERMAL_SLOPES.md#1-a-consequence-of-the-six-cube-calculation) also covers the small extension to $1.0200052$ at rate $.0102$.

This uses the analytic estimates, graph arguments, interval computations and integer counts of [the endpoint proof](WILSON_PARALLEL_CONTACTS.md) and its dependencies. The new calculation avoids extrapolating the spectrum by monotonicity. The proof chain still needs review. Its units are those of a fixed lattice. A construction at vanishing lattice spacing with a positive physical spectral gap is a different requirement.

## 2. Two kinds of magnetic insertions

Use bars for quantities at $B$. Keep $c_j=I_{j+1}(b)/I_1(b)$, $u=c_1$, $a=2u$, $w=u^4$, $t=aw$, $b_*=b+4t$, $X=\chi_1$ the full fundamental trace and $v_b=e^{bX/2}/(2I_1(b)/b)$. In the magnetic probability $\nu$ the face weight is $H_*=v_b(1+tX)^2$, with constant coefficient $c_*$. The [rotated columns](WILSON_EIGENVALUE_BUDGET.md#2-scaling-the-actual-compression) involve $Z_p=\sqrt w(X_p-a)/(1+tX_p)$. After deleting a face of a Gram matrix entry the two possible insertions, apart from powers of $\sqrt w$, are
$$
      F=(X-a)(1+tX)v_b,\qquad h=(X-a)^2 v_b .
$$
Use unnormalized characters $\chi_j$ and subscripts for coefficients. From [the two-link lemma §5](WILSON_PAIR_EXTENSION.md#5-radial-factors-and-the-shared-edge), the coefficients $\alpha_j$ of $(X-a)v_b$ satisfy $0\le\alpha_j\le x^{-.28}\bar\alpha_j$. Thus $0\le F_j\le x^{-.28}\bar F_j$ by the product rule, including $j=0$. We prove
$$
              0\le h_j\le x^{-1.5}\bar h_j\qquad(j\ge0).              \tag{3}
$$
This also sharpens the estimate needed for the undeleted mark in [the dilation argument](WILSON_DILATION_INTERVAL.md#5-which-mark-is-cheaper).

Write $\dot f=bf'(b)$, $r_i=I_{i+1}(b)/I_i(b)$ and $q_i=r_i/b$. For $j\ge1$ put $z_j=b(\log c_j)'$. We have $.90j\le z_j\le j$ and
$$
 \frac{\dot\alpha_j}{\alpha_j}
   =z_j+\frac{-j+b^2(r'_{j+1}-u')}{z_j}\le j-1 .
$$
Indeed $r'_{j+1}\le 1/6$ and $u'\ge .90\cdot.239>1/6$. The lower bound on this derivative ratio is $-.28$. In particular $h_0=\alpha_1$ satisfies (3). For $j\ge2$ put $A=\alpha_{j-1}+\alpha_{j+1}$, $D=2u\alpha_j$. By the same ratio calculation as in the dilation argument,
$$
            h_j=A-D,\qquad (j-1)D\le .289 A .
$$
It follows that $h_j>0$ and
$$
     \dot h_j+1.5h_j\ge1.22 A-(j+1.5)D>0
$$
since $3.5\cdot .289<1.22$.

For $j=1$, use $c_2=1-4u/b$ and $u'=1-3u/b-u^2$. Then
$$
 h_1=6c_2'-8uu'
    =8b^3 q_1^2 D_0,\qquad D_0=q_1-q_2+q_2(2q_3-3q_2).
$$
For example, the recurrence gives $2u-3r_2=u r_2(2r_3-3r_2)$ in this simplification. The bounds $q_1\ge.239$, $q_3\ge.123$, $q_i\le1/(2i+2)$ imply $D_0\ge.03$. Also $-.10q_i\le\dot q_i\le0$, so
$$
 \dot D_0=\dot q_1+(2q_3-6q_2-1)\dot q_2+2q_2\dot q_3
    \ge-.10(1/4+1/24)>-.03 .
$$
This proves $\dot h_1>0$ and completes (3).

## 3. Square Gram matrices including high degree

Write $\beta_i$ for the operator norm of the Gram matrix of $\prod_{p\in S}Z_p$ in $\nu$ at $|S|=i$. Use the same rounded upper bounds $d_i^*$ as in [unused sides §4](WILSON_UNUSED_SIDES.md#4-resulting-magnetic-norms), in millionths
$$
                 (12791,753,880,772,543,318,161,71).
$$
We claim
$$
              \beta_i/.97796^2\ \le\ x^{1.5i}d_i^*
                       \qquad(1\le i\le8).                          \tag{4}
$$

**One and two squares.** The mixed staple and adjoint estimates use the upper conditional moment recursions and radii of [the pair extension](WILSON_PAIR_EXTENSION.md#6-the-recursions-with-extra-plaquette-factors). The fundamental uniform pair estimate uses the nonnegative supremum for the scalar product, so the $c=0$ row criterion there covers it. The uniform single-link estimates and exponential replacement errors decrease with the upper field and $t$. This keeps the same $I_j,M_j$ in [the mixed-moment calculation](WILSON_STAPLE_PRODUCTS.md#2-products-around-one-deleted-face), and the same nonnegative $R_{\ell,k},Q_{\ell,4}$ in [the unused-side calculation](WILSON_UNUSED_SIDES.md#3-four-selected-sides-and-the-adjoint-matrix). The affine inequalities on the powers of $m_i$ use smaller fields on the same interval of squared staple lengths.

For a single insertion, multiply its old $L^\ell$ price by $x^{-.28}$. Indeed the coefficient factors, after extracting the fundamental mean on selected sides, also contain $c_j(3b_*)/c_1(3b_*)$, which is increasing in $b_*$. For fewer than four sides the remaining majorant is homogeneous of degree $\ell$ in the absolute coefficients before taking the $\ell$-th root, with positive character product rules. For four selected sides first dominate the absolute coefficients by the scaled endpoint coefficients. In the *endpoint* leading coefficient allocate $1.767$ to the absolute half trace of the directions and use the remaining budget $.050$ with the trivial trace bound. This gives exactly the scaled four-side estimate, irrespective of the actual size of the leading coefficient at $b$. All constant terms, error norms and factorial tails admit the same multiplier.

For a repeated face use (3) in the [repeated coefficient rules](WILSON_MAGNETIC_PAIRS.md#2-conditional-choices-and-moment-rules). This allows $x^{-1.5}$ times the old bound with any number of chosen links, including zero. In the degree-$i$ matrix an entry with $n$ distinct faces has $2i-n$ repeated faces and $2n-2i$ singles. The ratio of normalizers costs at most $c_*^{-n}$ by [the two transfers](WILSON_MAGNETIC_HEXAGONS.md#3-deletions-in-different-planes). By [the denominator estimates](WILSON_PAIR_EXTENSION.md#6-the-recursions-with-extra-plaquette-factors) the upper multipliers combine with $w^i$ to give an exponent of $x$ at least
$$
      3.6i-.011n-1.5(2i-n)-.28(2n-2i)\ \ge\ 1.5i
                           \qquad(i\le n\le2i).                     \tag{5}
$$
All row estimates are sums of these positive costs. This proves (4) at degrees one and two with the original Schur vectors.

**Higher degrees.** Apply [the exponential-moment proof](WILSON_MAGNETIC_DEGREES.md#2-a-magnetic-exponential-moment) to $Z'_p=x^{-.75}Z_p$. The new prefactor in $(Z'_p)^2$ is $w'=x^{-1.5}w\le x^{2.1}\bar w$. Thus its uniform upper bound remains $\bar\zeta$, and we use the original chord slope $s_{\max}=(e^{9\bar\zeta}-1)/\bar\zeta<10$. The interpolating weight is $H_s=H_*+s w'h$. Its character coefficients are nonnegative by (3), so the original transfer-order lower bound $c_*+sw'h_0$ applies to the denominator. The perturbation radius and all single-link ratios in that proof are no larger than at the endpoint. By (3) the deleted expectation of $h$ is at most $x^{-1.5}$ times the old upper bound, also for the tail.

On $0\le s\le s_{\max}$,
$$
   \frac{\bar c_*+s\bar w\bar h_0}{c_*+sw'h_0}
   \le\frac{\bar c_*+s\bar w\bar h_0}{c_*+swh_0}
   \le x^{-.20}.
$$
The middle denominator is at least one and its derivative with respect to $\log b$ is at most $.011+10\cdot5\cdot.003581<.20$ since $h_0=4u'\le1$ and $\dot h_0\le0$. The entire upper log derivative in $s$ is therefore multiplied by at most $x^{2.1-1.5-.20}\le1$, using right endpoints in the numerator and left endpoints in the denominator as before. The same 512 intervals prove
$$
              \log\mathbb E_\nu\exp(9\sum_p (Z'_p)^2)
                          <22.491422 .
$$
The degree-two norm of the primed system is bounded by the endpoint price by (5). Applying [the degree recursion](WILSON_MAGNETIC_DEGREES.md#3-from-degree-two-to-the-other-products) with $R=3.39$ now gives the remaining entries of (4) upon undoing the rescaling.

## 4. The six-link magnetic matrix

Use $J$ for the planar and bent six-link residuals, with both signs, in [the nine-family comparison](WILSON_ADJOINT_DETOURS.md#6-resulting-comparison). This section estimates its magnetic Gram norm for the empty rotated coordinate. We show that after the electric column weight, its numerical upper bound gains a multiplier at most $x^{4.28}$ relative to the endpoint calculation.

In [the expansion of one magnetic entry](WILSON_MAGNETIC_HEXAGONS.md#4-the-magnetic-matrix-for-j_0) there are at most four deleted-face insertions. For $q=0$ or $t$ the scalar coefficients before multiplication by $U-uI$ are
$$
   C_j=c_j+q(\alpha_j/(j+1)+2u c_j)
       =(1+2u q)c_j+2q c_j' .
$$
The constant leakage is $C_1-u C_0=2q u'$. The scalar part of the matrix estimate uses the coefficients of $(X-a)(1+qX)v_b$, bounded by $x^{-.28}$ times the corresponding endpoint coefficients. For its other part, use the difference $D_j=c_{j-1}-c_{j+1}=2(j+1)c_j/b$:
$$
 C_{j-1}-C_{j+1}
     =D_j\left[1+2q\left((j-1)/b+r_{j+1}\right)\right].
$$
The bracket is at most its endpoint value since $q/b\le \bar q/B$. Thus this channel costs at most $x^{-.10}$ times its endpoint estimate. The recorded error terms, leakage and conditional norm sums permit $x^{-.28}$ per insertion. The direct supremum with no selected link is at most $(1-u)e^b(1+2t)/(2I_1(b)/b)$. In fact $(1+u^2-uX)e^{bX}$ increases up to $X=2$ since $u/b\le1/4<(1-u)^2$. The supremum bound increases with $b$ by $u'\le 1/4<(1-u)^2$.

The outer moments of the selected links in (4) of the magnetic entry calculation retain their prices. The fields after exponential replacements have deterministic staple coefficients bounded by $b_*$ and the same pair and single moment caps. In the expansion of each mixed moment the coefficients are kept outside the expectations and the upper bounds are nonnegative. In particular the old product optimizations apply. Shared undeleted matrices have the same $1+u$ upper bound with $\bar u$ in place of $u$. The normalization comparison by one holds throughout. This proves an upper multiplier $x^{-1.12}$ before the electric weight for all the estimates by deleted insertions.

**The diagonal alternative.** For several entries the smaller estimate is Cauchy–Schwarz using the [Parseval calculation](WILSON_MARKED_FACES.md#2-the-two-face-diagonal-from-parseval). Denote its four nonnegative quantities by $I,J_1,K,V$, writing $J_1$ for the fundamental projection norm squared called $J$ there. For $B/5\le b\le B$ the new [interval calculation](scripts/wilson_magnetic_interval.py) gives
$$
 \begin{array}{c|rrrr}
  & I+\dot I&J_1+\dot J_1& K+\dot K& 2V+\dot V\\ \hline
  \text{lower bound}&.67369&.014713&2.15457&.000326
 \end{array}                                                        \tag{6}
$$
Hence $I,J_1,K$ cost at most $x^{-1}$ times their endpoint values, and $V$ at most $x^{-2}$. The other factors of that calculation are increasing Bessel ratios or uniform upper moments. This proves the multiplier $x^{-1}$ on the diagonal estimate, since $V$ enters under a square root. For $0<b\le B/5$ the normalization comparison by one and the pointwise trace bound give at most $4(1+u)^4\le4(1+B/20)^4<5$. The maximum of the two recorded diagonal prices exceeds one, so $x^{-1}$ times that maximum also suffices here.

For reproducibility the four quantities in (6) are the explicit expressions in [the diagonal proof](WILSON_MARKED_FACES.md#2-the-two-face-diagonal-from-parseval). Use $y=X/2$ and
$$
 L_i(s)=\int y^i e^{sy}\,dU,\qquad
 \mathbb E_{\rm Haar}[y^i v_b^p]=L_i(pb)/L_0(b)^p,\qquad
 \frac{d}{db}\mathbb E_{\rm Haar}[y^i v_b^p]
   =p\frac{L_{i+1}(pb)-uL_i(pb)}{L_0(b)^p}.
$$
For $p=1,2$ use the series through order 31 in the exponential, integrating powers $y^{2j}$ by $\binom{2j}{j}/(4^j(j+1))$ and odd powers by zero. The error for each $L_i$ is at most $2(2B)^{32}/32!<10^{-23}$. The program propagates intervals for both a value and its derivative by the product rule. It starts on the full interval $[B/5,B]$ and bisects any interval on which one of the four signs is undecided. The 138 accepted intervals cover the closed range and require depth at most eight. The endpoint values are also checked against the independent character calculation in the marked-face verifier.

We can now preserve each minimum in the absolute matrix by the common upper multiplier $x^{-1.12}$. Multiplying by the electric column factor $u^6$ gives $x^{5.4-1.12}=x^{4.28}$. The sign weights with the final parameters $(1.54,.0113),(3.39,.0134)$ are valid by the [rung comparison](WILSON_PAIR_EXTENSION.md#5-radial-factors-and-the-shared-edge). This proves the promised strengthening of the magnetic estimate, including the $J$ row used in the last table.

## 5. The scale in the spectral test

We spell out why the power in (1) is six. Use the projection $P$ away from $T_\mu^{1/2}L$ and the positive transfer $T_\mu$ of [the eigenvalue estimate](WILSON_EIGENVALUE_BUDGET.md#2-scaling-the-actual-compression). Set $C=P T_\mu^2P/\ell_0^2$. Its squared Hilbert–Schmidt norm is at least $U_b(4;6^3)$ by interlacing. If (1) failed, there would be a scalar $\alpha$ with
$$
    0<\alpha\le x^{-3},\qquad R=\alpha C,\qquad
                   \|R\|_{\rm HS}^2=.01020 .                        \tag{7}
$$
Here $\alpha$ may exceed one. The construction uses the positive decomposition of the **actual compression**, scaled in every column by the same square root. Let $Rh=z^2h$, $\|h\|=1$, $z>0$. Then $z\le .01020^{1/4}<.31858$ and $\alpha\|T_\mu h\|^2=\ell_0^2 z^2$. The following checks account for each use of $\alpha$.

* If a family of magnetic columns has unscaled Gram norm at most $D_m$, including its electric weights, its scaled directional contribution is bounded by
$$
   \frac{\alpha D_m}{\ell_0^2}\langle h,T_\mu h\rangle
                  \le \sqrt\alpha\, z D_m/\ell_0 .                 \tag{8}
$$
  The common ratio $C_L/\ell_0\le .97796^{-2}$ holds by [the two-link lemma](WILSON_PAIR_EXTENSION.md#6-the-recursions-with-extra-plaquette-factors). By (4), §4 and [the single-layer dilation comparison](WILSON_DILATION_INTERVAL.md#7-paying-for-the-smaller-detour-coefficients), each magnetic bound used in the table or the first eight square degrees gains at least $x^{1.5}$ as an upper multiplier. Thus $\sqrt\alpha$ is paid in (8). In particular one does not replace $\alpha\langle h,T_\mu h\rangle$ by $\ell_0 z$ on its own.
* Every trace charge gets a factor at most $\alpha$. The [degree-weighted square calculation](WILSON_PAIR_EXTENSION.md#6-the-recursions-with-extra-plaquette-factors) extracted $x^{3.6-.56-.0106}$ on the logarithmic derivative before bounding it by its endpoint value. Keep that factor at parameter two, using the same old upper bound on $Z(2)/D$ and lower bound on $\lambda/D$. Thus the actual sum of the scaled square readings weighted by $i2^{i-1}$ is still below $.191773$.
* In [the trace accounting](WILSON_DILATION_INTERVAL.md#8-application-to-the-trace-estimates), the ordinary and branching circuit bounds have at least six traversals with the upper multiplier $x^{.84N}$ or better. This applies before summing any tail. In the rung replacement the distinguished polygon alone has at least six. Both bounds for a mark in §5 of that argument have nonnegative remaining powers. The two trace prices of $J$ allow $x^{4.2}$, including the product with the marked insertion. The single traceless replacement at a touching vertex uses $u^8 x^{-1.12}/c^2$ in place of the endpoint weight and the higher spins have at least eight strands with at most one inverse $c$. All these exponents exceed three. The same conclusion holds after taking sums and minima of these positive estimates, including separately in each flux sector.
* The gains on the square readings for linear parts of the six-link columns are ratios of readings at the **same scale**. The linear comparison in [the eigenvalue budget §5](WILSON_EIGENVALUE_BUDGET.md#5-how-a-given-square-degree-contributes) is homogeneous in these readings, and its nonnegative upper coefficients are no larger by [the two-link lemma §7](WILSON_PAIR_EXTENSION.md#7-the-path-prices). One may keep the original numerical upper coefficients and the same ordering of slopes.

No further dependence on the scale occurs in the [supporting lines and cubic calculation](WILSON_ADJOINT_DETOURS.md#6-resulting-comparison). For example, for an empty reading with coefficient $a_i$ and a remaining charge at $m\ge a_i$, the trace cost is bounded by $a_iT_i+(m-a_i)U_{+,i}$ using the two **scaled** trace bounds just proved. The projection respects the mod-two sectors because the reference is neutral. In the other sectors use the squared trace exactly as in [the final comparison](WILSON_PARALLEL_CONTACTS.md#8-the-fourth-moment-and-propagation).

With the endpoint caps, put $m=.131970$, $A=.001015$, $Y=.005565$ and $(B_0,B_1,B_2,B_3)=(.01663,.00435,.00136,.00056)$ per sector. The term before the last sector charges is
$$
 P_0=.000674\cdot.191773
       +\sum_i [a_iT_i+(m-a_i)U_{+,i}]
                 +m\cdot.036820+3A^2+2AY+Y^2=.007861354867 .
$$
The sum uses the nine-family table. The nonzero higher-spin comparison still has $2(A+Y+B_1)+.000454<m$. Therefore (7) implies
$$
 .01020\le P_0+mB_0+6AB_1+2YB_1+3B_1^2+3B_2^2+B_3^2
                =.010193552867<.01020 ,
$$
a contradiction. This proves (1). All trace comparisons use $\lambda$ units. No absolute lower bound of $1.67219$ on $\lambda$ at smaller coupling has been used.

## 6. Infinite spatial volume

Equation (2) follows from (1) and the [period schedule at $.01020$](WILSON_WINDING_MOMENTS.md#7-six-cube-propagation-and-an-endpoint-detail). The [infinite-volume transfer proof §§2–3](WILSON_INFINITE_TRANSFER.md#3-passing-to-infinite-volume) gives clustering and the spectral exclusion on the positive-time Hilbert space for every periodic limit along even cubes.

For the nontriviality and injectivity conclusions at $0<b<1$ one needs a finite constant at the given $b$ in [the local inverse-moment proof](WILSON_INFINITE_TRANSFER.md#5-an-inverse-moment-for-every-local-polynomial). The bound $6^{3s/2}$ for erasing the convolution on $s$ links there works for every $b>0$. In a coordinate of degree at most $D$ the majorant in that proof has consecutive ratio bounded by
$$
          \frac{b}{2(k+2)}\left(1+\frac D{k+2}\right).
$$
This is below one for $k\ge b+D$. For the finite initial range one can use $(1+2(\lceil b+D\rceil+D+1)/b)^D$ in place of the constant uniform at $b\ge1$. For adjacent shifts use $2+4/b$ in place of six when $b<1$. This covers $k=0$ and the higher indices in the displayed two-shift estimate there. Thus the finite constant argument for the dense class of local polynomials and the absence of a kernel still apply. The conditional variance of the spatial half-plaquette is at least $3/[(4+6b)(3+12b)]$, giving a nonzero centered vector. This proves the stated infinite-volume conclusion. The vacuum is simple by the centered decay bound.

### Verification scope

~~~sh
python3 -B scripts/wilson_pair_extension.py
python3 -B scripts/wilson_dilation_interval.py --pressure
python3 -B scripts/wilson_magnetic_interval.py
~~~

These checks cover the new comparisons. The last script checks (6) at 160 and 256 bits and independently replays the diagonal constants, the logarithmic moment and the final rational sum. The [Lean file](UnifiedTheory/Audit/WilsonMagneticInterval.lean) proves finite implications including bounds used for (3), (5), the scale in (7), and the rounded final inequality. The continuous analytical arguments and previously computed boundary tables are external to those Lean checks. The statement is restricted to the Wilson convention above. In particular (1) gives no estimate in the weak-coupling limit $b\to\infty$.
