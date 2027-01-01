# A Wilson obstruction to spectra with two Laurent length variables

[Pressure comparison](WILSON_PRESSURE_DYNAMICS.md) · [Companion skew tori](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/sign/thermal_skew.md) · [Four-length theorem](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/sign/thermal_four.md)

There is a strong restriction on a proposed low-energy spectrum if its dependence on two box lengths is exactly as in (1) below. It suffices to impose that form at **one fixed value of the third spatial length**. Under the Wilson translation and spectator compatibilities, the only surviving exponents at that length are proportional to the spatial volume. The finite-size vacuum pressure vanishes on all sufficiently large boxes.

This is conditional. The Wilson transfers give the skew-torus identities used below. I do not know how to deduce (1) for their spectrum. In particular this result does not improve the general pressure power in [A77](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/exterior.md) without an additional hypothesis.

## 1. Statement

Use the same bulk-subtracted physical rectangular limits as in [A6](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/directions.md) and [K1344](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/sign/thermal_four.md). All comparisons keep the bare coefficient fixed at each cutoff. Require the compatible translations and the ordinary untwisted spectator reading in [K1250–53](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/sign/thermal_skew.md). Take $R$ in the interior of the common range.

Fix just one $v>R$. Suppose that for all $t,X,u>R$
$$
 Z(t,X,u,v)=\sum_{A,B,C,D} m_{ABCD}
     \exp\left[t\left(A Xu+B\frac X u+C\frac u X+
                                  \frac D{Xu}\right)\right].       \tag{1}
$$
The distinct quadruples have positive integer multiplicities. Each of the four coefficient sets is bounded above and has only finitely many distinct entries above each finite threshold. Finite sets are allowed. The displayed sum is finite in value at every indicated point. There is no factorization of multiplicities, choice of a common maximizing quadruple or regularity assumption in $v$. Equation (1) concerns the **entire** list at the fixed $v$.

Then every quadruple in (1) satisfies
$$
              B=C=D=0,\qquad A\le0,\qquad \max A=0 .               \tag{2}
$$
Thus at this $v$, for some integer $m_0\ge1$ and $\delta>0$,
$$
                0\le Z(t,X,u,v)-m_0\le K e^{-\delta tXu}
                         \quad\text{for large }tXu.                \tag{3}
$$
For the general physical pressures defined in [§1 of the pressure comparison](WILSON_PRESSURE_DYNAMICS.md#1-same-coefficient-pressures), this implies
$$
     p_1(s)=0\quad(s>R),\qquad
     p_3(X,u,w)=0\quad(X,u>R,\ w\ge v).                            \tag{4}
$$
The first identity rules out an extensive thermal trace in this class. Section 6 gives the finite-box spectral consequence.

Both the inverse-time example [A81](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/sharp.md) and [the scale-invariant pair example](WILSON_PRESSURE_DYNAMICS.md#5-a-nonzero-residual-with-vanishing-one-period-pressure) satisfy (1) before imposing skew compatibility. More generally any joint discrete sum on the seven monomials $tX^{\pm1}u^{\pm1}v^{\pm1}$ other than $tXuv$, with the same upper bounds and local finiteness for each coefficient set, has the required form at fixed $v$. Group the two possible powers of $v$ in each coefficient. The upper bounds ensure local finiteness of these grouped values. The proof below extends the spectator argument for the product example in K1250–58.

## 2. Two independent coefficient identities

Write
$$
          Y=tX/u,\qquad p=tu/X,\qquad q=t/(Xu).
$$
Then $t^2=Yp,\ X^2=Y/q,\ u^2=p/q$, and the exponent in (1) is
$$
                    A Yp/q + B Y + C p + D q.                     \tag{5}
$$
The letters $p,q$ in the proof denote ratios, distinct from the pressures $p_r$. At generic $X,u$ the four Laurent monomials give distinct energies for distinct labels. The ordinary $X,u$ exchange and uniqueness at these points imply $m_{ABCD}=m_{ACBD}$, using zero for an absent label.

First fix $A,C$ and set
$$
            G_{AC}(Y,q)=\sum_{B,D} m_{ABCD} e^{B Y+D q}.
$$
This converges for all positive $Y,q$. Indeed at fixed $X>R$ take $q$ arbitrarily small, $Y=X^2q$ and $p$ sufficiently large in (1). Both arguments can thus be made smaller than prescribed ones. Increasing either argument preserves convergence by the upper coefficient bounds. This argument also gives local uniform convergence and real analyticity.

The ordinary $t,u$ exchange gives
$$
                        G_{AC}(Y,q)=G_{AC}(1/q,1/Y).              \tag{6}
$$
In fact this exchange leaves $p$ and $X$ fixed. At fixed $Y/q=X^2>R^2$ vary $p$ through a sufficiently large ray. Both sides have exponents in $p$ given by $A X^2+C$. For generic $X$ they separate the pairs $(A,C)$. The slopes are bounded above with finitely many above any threshold. Comparing the first unmatched slope as $p\to\infty$ proves equality coefficient by coefficient. Continuity and analyticity give (6) everywhere.

Consequently
$$
            g_A(Y,p,q)=\sum_C e^{Cp} G_{AC}(Y,q)
$$
is finite for all positive $Y,p,q$. When $Yp>R^2$ first take $q$ small in (1), then increase $q$ by domination. For general $Y,p$ first choose $q$ so small that $p/q>R^2$. Equation (6) gives $g_A(Y,p,q)=g_A(1/q,p,1/Y)$ by nonnegative summation, and the right side is finite by the previous case. Again increase $q$ as needed. These bounds imply local uniform convergence, also with the integer coefficients replaced by complex numbers of no greater modulus. Only grouped series are being extended here. There is no use of physical tori of arbitrarily short length.

For a second identity let $k$ be prime and take the skew generators $(t,aX/k),(0,X)$, with $a\ne0\bmod k$ and with $u,v$ ordinary spectator periods. The ranges for the initial construction are $t,X/k,u,v>R$. The shift of order dividing $k$ replaces each $m_{ABCD}$ by
$$
            m^a_{ABCD}=\sum_{\ell=1}^{m_{ABCD}}\omega_{ABCD,\ell}^{\,a},
                \qquad \omega_{ABCD,\ell}^{\,k}=1.               \tag{7}
$$
The roots can be chosen independent of $X,u$ simultaneously for all powers at this $k$. Here are the details needed to apply the continuation argument of K1252–53. On a compact spatial box the positive multipliers of $A,B,C,D$ in the energy are bounded above and away from zero. Thus only finitely many labels can exceed any fixed exponent threshold anywhere on the box, and the magnitude of the tail has the ordinary earlier-clock bound. For a chosen label filter out the other finitely many nearby exponents by the product of time shifts in K1253. After removing the chosen exponential, the real limit at integer time $T$ is its coefficient times the product of eigenvalue differences, with an $O(e^{-T})$ remainder by choosing a unit margin. In either spatial variable separately the filtered functions have a holomorphic bound $O(e^{K T})$ on a small fixed neighborhood by the swapped or the spectator reading. The two-constants inequality on half-discs then makes the successive differences locally summable on smaller neighborhoods. The limit is separately analytic. Off the crossings, dividing by the product gives a continuous function with values in a finite set. Its constant value on an open subbox continues after multiplication by the product across the entire box. Choose the roots at a common generic base point and enlarge the boxes. This proves (7) also at the level of the summed trace through crossings.

Superscripts $a$ on $g_A,G_{AC}$ denote the same replacement. Interchanging the first two axes gives $t'=X/k$, $X'=kt$, and residue $b=a^{-1}\bmod k$ up to reflection. Now $Y'=Y,\ p'=1/(k^2q),\ q'=1/(k^2p)$. We claim
$$
              g_A^a(Y,p,q)=g_A^b(Y,1/(k^2q),1/(k^2p)).            \tag{8}
$$
At fixed $p,q$ with $p/q>R^2$, vary $Y$ along a sufficiently large ray. The slopes $A p/q+B$ in $Y$ are identical in the two readings and separate $(A,B)$ for generic $p/q$. Both expansions converge absolutely there. Uniqueness first gives the equality for each $(A,B)$, which can be summed over $B$ with the factor $e^{BY}$. The absolute convergence of the grouped series and real analyticity extend the identity to all positive arguments. The same proof on ordinary rectangles gives (8) with $k=1$ and no twists.

## 3. The sign supplied by the spectator

The crucial sign for (8) is
$$
                 G_{AC}^a(Y,q)\ge0\qquad (Y/q>k^2 R^2).          \tag{9}
$$
It would be invalid to assign this sign to individual characters.

Fix generic $X>kR$ and choose $M>R^2/X$. Set
$$
               p=M N\tau,\qquad q=1/\tau,\qquad Y=X^2/\tau.
$$
Then $t=X\sqrt{M N}$ and the spectator $u=\sqrt{M N}\,\tau$ is a positive multiple of $\tau$ at fixed $N$. The spectator transfer is untwisted. For every sufficiently large real $N$ the trace, after removing the factor $e^{M N\tau U}$ with $U=\max_{A,C}(X^2 A+C)$, has a positive integer spectrum in $\tau$ above $R/\sqrt{M N}$. Its expansion is
$$
           \sum_{A,C} e^{-N\tau\lambda_{AC}}G_{AC}^a(X^2/\tau,1/\tau),
           \qquad \lambda_{AC}=M(U-X^2 A-C).                     \tag{10}
$$
The distinct slopes start at zero and have finite prefixes.

Apply the positive coefficient extraction [K1255–56](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/sign/thermal_skew.md#3-a-positive-spectral-coefficient-extraction). For $r=\max(\tau,X^2/\tau)\ge X$, equation (6) gives
$$
 \left|G_{AC}^a(X^2/\tau,1/\tau)\right|
       \le G_{AC}(r,r/X^2)
       \le d_{AC}e^{K(r-X)},\qquad d_{AC}=G_{AC}(X,1/X),
$$
where $K\ge0$ bounds $B+D/X^2$ from above. The common factor is finite for every $\tau>0$ and grows at most exponentially as $\tau\to\infty$. The required sum is exactly
$$
          \sum_{A,C}e^{-\lambda_{AC}}d_{AC}
               =e^{-MU} Z(\sqrt{XM},X,\sqrt{XM},v)<\infty.        \tag{11}
$$

For clarity, the extraction uses all real $N$ in a ray. After subtracting the previously obtained positive lists and translating by $-N\lambda_j$, the transform is the target coefficient plus a remainder of exponential rate at least $N(\lambda_{j+1}-\lambda_j)-K$ at large $\tau$. Comparing two such translated lists by their first unmatched atom gives exact stabilization below the smaller of these thresholds. A negative stabilized atom would have to belong to some earlier list shifted by $N(\lambda_i-\lambda_j)$ for every sufficiently large real $N$. Only countably many $N$ can do this. Convergence of the transforms at each fixed $\tau>0$ follows by bounding the tail beyond $N(\lambda_{j+1}-\lambda_j)/2$ at a sufficiently small earlier clock, as in K1256. For a finite final slope the remainder is zero and any fixed positive slope gap works in this argument. Thus each coefficient of (10) is a positive Laplace transform. Taking $\tau=1/q$ and extending in $X$ by continuity proves (9).

## 4. From the sign to an upper bound on every coefficient $C$

Take $Yp>R^2$ and let $q$ vary freely. On the right of (8), the last argument is $q'=1/(k^2p)$ so $Y/q'>k^2 R^2$. By (9), for a common upper bound $C_+$ on the coefficients $C$,
$$
 e^{-C_+/(k^2q)}g_A^a(Y,p,q)
      =\sum_C e^{(C-C_+)/(k^2q)}G_{AC}^b(Y,1/(k^2p))
$$
is nondecreasing in $q$. In particular the threshold on $Yp$ is independent of $k$.

Choose primes increasing to infinity and nonzero powers $a$ so that the phases of (7) approach one for each fixed label. For the first $n$ labels, or all if fewer, let $J$ count the individual roots. Choose a prime $k>n^J$. Among the $k$ vectors of their phase powers modulo one, two lie in the same box of side $1/n$ in the unit $J$-cube. Their difference gives the required nonzero power. The roots may vary with $k$. Absolute convergence gives pointwise convergence of each grouped trace to its unsigned value. Hence
$$
                q\longmapsto g_A(Y,p,q)
                 \text{ is nondecreasing whenever } Yp>R^2.       \tag{12}
$$
Now use the ordinary version of (8). For $Y/q>R^2$ the function $p\mapsto g_A(Y,p,q)=g_A(Y,1/q,1/p)$ is nonincreasing. A single term with $C>0$ would instead force divergence as $p\to\infty$ by integer positivity. Therefore **every $C\le0$**. The $X,u$ exchange gives every $B\le0$ as well.

## 5. Discreteness removes the remaining terms

At fixed $A,C,q$, let $Y\to\infty$ in (6). The left side is bounded by an earlier sum since $B\le0$. On the right remove a common upper bound on $D$ in the exponent before applying monotone convergence. This gives
$$
           \sum_D m_{A0CD}e^{Dq}=
                     \sum_{B,D} m_{ABCD}e^{B/q}<\infty.           \tag{13}
$$
The right side implies there are only finitely many terms at $B=0$, by integrality. Its remaining terms are $O(e^{-c_1/q})$ as $q\downarrow0$ for some $c_1>0$ by the gap between zero and the strictly negative $B$ values and convergence at one earlier inverse clock. If there are no such terms the error is zero. The left side is analytic at zero. Its difference from its constant term therefore vanishes identically. Positivity in (13) rules out every $B<0$, and taking the second derivative of the finite sum at zero rules out all $D\ne0$. By exchange all $C=0$.

## 6. Physical pressure and spectral scope

Let $A_*=\max A$. The top exponent at the selected $v$ is $A_*Xu$, so
$$
                  p_2(X,v)=p_1(v)=A_*/v\qquad(X>R).
$$
For $R<X<v$, monotonicity gives $p_1(v)\le p_1(X)\le p_2(X,v)=p_1(v)$. But $s^2p_1(s)$ is nonincreasing by A77 after both spectator limits, which excludes a positive constant on this interval. Thus $A_*=0$, and $p_1$ vanishes everywhere above $R$. Discreteness and convergence in (1) give (3). Since $p_3(X,u,v)=0$, monotonicity in the last spatial length gives (4).

In particular $c(L)=Lh(L,L,L)=0$ for $L\ge v$. Throughout that range every reading of a box with minimum side at least $v$ has largest exponent zero. Thus $W(L)=Z(L,L,L,L)$ is nonincreasing there and bounded. The [four-length result K1345–46](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/sign/thermal_four.md) gives separation by a fixed positive energy above finitely many levels on sufficiently large boxes of bounded aspect as specified there. The [field implication D216–21](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/plateau.md) additionally requires its continuum reconstruction and local-field hypotheses.

Equation (1) is a substantive restriction. A dispersion involving $\sqrt{m^2+a/X^2+b/u^2}$ need not have that dependence, even with an arbitrarily small $m$. Neither skew symmetry nor the single reference estimate proves the Laurent form. The argument excludes the stated class of low-energy proposals and leaves the general Wilson upper bound open.

## 7. A sufficient condition on a single varying length

One can replace (1) and its coefficient assumptions by a slice condition. At the same single $v$, suppose that for each fixed $u>R$ the entire exponent list as $X$ varies has the form
$$
            \left\{\alpha_i(u) X + \beta_i(u)/X\right\}_i
                          \qquad (X>R),                          \tag{14}
$$
counted with multiplicities. Each of the two coefficient sets at that $u$ is bounded above with finitely many distinct entries above each finite threshold. No matching of the indices at different $u$ is assumed. Conclusions (2)–(4) still follow. Here are details, including the change needed in the continuation step.

**Recovering the joint labels.** Put $s=X^2,\ r=u^2$ and multiply the ordered exponents by $\sqrt{sr}$. On each line $r$ fixed the resulting multiset consists of affine functions of $s$. The same holds on each line $s$ fixed by symmetry. The total rank is fixed, possibly infinite, since it is fixed along every line in both directions. Each finite ordered entry is continuous. Indeed on compact spatial neighborhoods an earlier-clock bound controls the number of exponents above any fixed threshold. Along a converging sequence of shapes extract the ordered entries, allowing $-\infty$, and pass to any later-clock trace by the uniform exponential tail. Uniqueness of the exponential list at the limiting shape gives the asserted continuity.

In any open box and for each finite available rank $n$, choose a point and a finite rank $m\ge n$ separated from the next lower level there, or the last rank. Pass to a smaller box retaining the separation. Shrink the open box further so that each of the first $m-1$ adjacent rank differences either vanishes identically or is strictly positive, by taking an open subset of positivity whenever available. Each of these first $m$ ordered entries is now separately affine. Along a coordinate line only finitely many affine functions can be near these ranks on a compact subinterval, by the coefficient bounds. A crossing of distinct lines at these ranks would change the multiplicity pattern. Separate affine interpolation therefore gives the polynomial
$$
                      A sr+B s+C r+D
$$
for each of the retained entries on the box.

Such a polynomial occurring with multiplicity $j$ on an open box occurs with at least that multiplicity everywhere. For each fixed $r$ in the box, a countable family of affine functions cannot agree with a specified affine function at every point of an interval with multiplicity $j$ unless at least $j$ of the functions agree identically. Extend first along these rows and then along every column. Collect all the polynomials found on open boxes, taking their largest open-box multiplicities. These maxima are finite by the preceding global inclusion. There are only countably many polynomials, since their values at four corners of an interior rectangle determine them and each corner has countably many values.

Any finite collection of distinct polynomials occurs simultaneously with these multiplicities away from their coincidence sets, and hence everywhere by continuity of the ordered entries and the local earlier-clock bound. On a compact box in the interior only finitely many polynomials can reach a given lower threshold. To see this, enclose it strictly inside a larger rectangle. Bilinear interpolation uses four positive weights uniformly bounded away from zero on the inner box. The four corner values are bounded above, so reaching the threshold forces all four corner values to be bounded below as well. Only finitely many choices remain. Thus the collected family exhausts each finite rank everywhere, since it does so on a dense open set for each rank by the smaller-box construction, and the local finiteness just proved passes that assertion to limits. This gives the joint labels in (1).

**Which bounds remain available.** The sets $Ar+B,Cr+D$ for each fixed $r>R^2$ and $As+C,Bs+D$ for each fixed $s>R^2$ have the bounds in (14), up to fixed positive factors. Indeed every polynomial restricted to one line must coincide identically with one of the affine functions on that line. These projected bounds need not give bounds on all four coefficients separately. They suffice for both coefficient isolations at generic shapes, for the slope list in (10) and for $K$ in (11). With $A$ fixed, $B$ and $C$ have the required upper bounds and finite prefixes. With $A,C$ fixed, $D$ is bounded above as well. Thus $G_{AC}$ converges at all positive arguments as before and (6) and (9) hold. The compact finiteness argument above supplies the finite filter in the continuation through crossings for (7). Its uniform tail follows from the earlier-clock bound.

**Continuation using the sign.** In this variant we only assert absolute convergence of $g_A$ at physical arguments. Identity (8) first holds where $t,X/k,u>R$, by the same $Y$-slope isolation. Fix $A,Y,p$ with $Yp>R^2$, and write $Q=\min(Y,p)/R^2$. The original rectangle is physical at every $0<q<Q$. The left side in §4, with an upper bound $C_+$ for this $A$, is real analytic there. For $g_A^a$ this follows by absolute convergence at neighboring $q$ values, since only $Dq$ varies in the grouped series. For sufficiently small $q$ the identity of §4 expresses this analytic function as a positive Laplace series in $z=1/q$ with rates $(C_+-C)/k^2\ge0$ and coefficients $G_{AC}^b(Y,1/(k^2p))\ge0$.

This positive series converges and represents the function for every $z>1/Q$. Otherwise its abscissa of convergence $z_*$ is in this interval. From the right all the signed derivatives, after multiplication by $(-1)^n$, converge by monotone convergence to the corresponding moments at $z_*$. They are finite by analyticity of the left side there. Its Taylor series at $z_*-\epsilon$ expanded about $z_*$ therefore sums, by nonnegative interchange, to the Laplace series at $z_*-\epsilon$ for small $\epsilon>0$, a contradiction. This proves the monotonicity used in §4 on the entire physical interval. The prime phase limit there is dominated by the physical unsigned series. Ordinary exchange now gives monotonic decrease in $p$ at fixed $Y/q>R^2$ for all sufficiently large $p$, which is all that is needed to exclude $C>0$. Sections 5–6 then apply. After $B=C=D=0$ the required bounds on the remaining $A$ follow from any one projected slope set.

The slice condition (14) remains an extra hypothesis on the full spectrum. An approximation of a few levels by functions of that form does not justify the proof.

## 8. Reproducibility

Run `python3 -B scripts/wilson_pressure_upper.py` to reproduce [the check record](data/wilson_pressure_upper.json). The [script](scripts/wilson_pressure_upper.py) verifies the coordinate changes, the isolated slopes, the spectator normalization and majorant, the derivative sign and the squared-length interpolation formula. It also constructs a phase alignment example at the prime $65537$. It does not verify the analytic limit arguments or establish a Wilson spectral ansatz.
