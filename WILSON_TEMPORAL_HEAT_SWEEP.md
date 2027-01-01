# A single numerical window inequality on the time cuts

27 December 2026 (New York) · Proof for review · [Fixed-volume cut laws](WILSON_MUTUAL_CUT_LAWS.md) · [Four-dimensional windows](WILSON_WINDOW_VARIANCE.md) · [Selected fields](WILSON_LOCAL_TO_SELECTED.md)

## 1. The test

Use the ordinary four-cubes and the two hypotheses of [the cut law theorem](WILSON_MUTUAL_CUT_LAWS.md#1-statement), at every large fixed physical period $P$. Fix an integer $\ell>2t_0$. Mark an even number $n=2\lfloor P/(2\ell)\rfloor$ of spatial cuts around the time circle at times $\lfloor jPD/n\rfloor$ in ticks. The largest physical spacing tends to $P/n$ as the mesh is removed and to $\ell$ when $P$ then increases. None of the cuts is a smeared or blocked observable. Use the joint law of the full spatial cuts $X_0,\ldots,X_{n-1}$, including all sectors.

Let $P_i$ integrate the single cut $X_i$ conditional on all others, and $Q_i=I-P_i$. It uses just $X_{i-1},X_{i+1}$. For surrounding values $x,z$ and adjacent lengths $u,v$ in ticks, the resampling law is
$$
              \frac{Q^u(x,y)Q^v(y,z)}{Q^{u+v}(x,z)}\,dy             \tag{1}
$$
in the original reference. Here $Q$ without a subscript is the Perron-normalized transfer.

Choose **one** integer $k\ge2$ and put $w_j=\sin(\pi j/(k+1))$, $c=\cos(\pi/(k+1))$. For $k$ consecutive positions $J$, number the internal positions $j=1,\ldots,k$ and set $H_J=\sum_{j\in J} w_j Q_j$ with indices translated accordingly. The proposed numerical input is
$$
 \boxed{\displaystyle
 \|H_J f\|^2
      \ge \lambda\sum_{j\in J}w_j^2\|Q_j f\|^2-\delta_{D,P},
                  \qquad \lambda>1-c.}                             \tag{2}
$$
Here $|f|\le1$ is any real function of the $k$ internal and the two adjacent bounding cuts. The norms are taken under the actual joint law. Each $\delta_{D,P}\ge0$ must tend to zero with $D$ at **each fixed, sufficiently large $P$**. It can depend on $P$, and $\lambda$ must be independent of $P$. Use every position of $J$, with $n>2k+2$. This is one type of inequality, at the indicated length and on the spatial tori of the sequence. It does not reduce the spatial torus to a fixed size.

Under (2), all bounded local positive-energy readings on the original cubes have ordered spectral threshold at least
$$
   \boxed{\displaystyle
      m=\ell^{-1}\operatorname{arcosh}\left(\frac{1+\sqrt{1+2\Gamma}}{2}\right),
              \qquad \Gamma=\frac{\lambda-1+c}{c}>0 .}              \tag{3}
$$
For example the threshold on $\lambda$ for $k=8$ is about $.06031$, and for $k=64$ it is below $.001169$. With the full hypotheses of [the local-to-selected argument](WILSON_LOCAL_TO_SELECTED.md) this also yields a gap in the selected Wightman theory. The test (2) remains to be proved on that sequence. This time-only procedure removes the separate qualitative input of the [four-dimensional window test](WILSON_WINDOW_VARIANCE.md) by changing the variables updated and the required order of limits.

## 2. The window sums

First, (2) holds for any $|f|\le1$ on the whole list with the same defect. Conditional on the two bounding cuts, the remaining exterior cuts constitute independent randomization relative to the inside. Realize that exterior by a measurable function of the bounding cuts and one fresh independent uniform number. At each fixed number apply (2) and integrate the number. Formula (1) ensures that the internal conditional updates of the resulting test are exactly the restrictions of those for $f$. This proof uses standard Borel spaces, as holds for the finite lists of compact group variables.

Put $H=\sum_i Q_i$, $h(f)=\langle f,H f\rangle$, $V_r=\sum_i\langle Q_i f,Q_{i+r} f\rangle$. Then $V_0=h(f)$ and $V_r\ge0$ at circular distances at least two by commutation. Sum (2) over the $n$ windows and divide by $L=\sum_{j=1}^k w_j^2$. The coefficients of $V_r$ are the normalized autocorrelations of the sine list extended by zero. They are one at zero, $c$ at both nearest neighbors by the sine recursion and at most $c$ everywhere else by unimodality of the autocorrelation. For the latter write the list as a positive sum of indicators of centered intervals and count overlaps. It follows that
$$
      \|Hf\|^2\ge\Gamma h(f)-\frac{n\delta_{D,P}}{cL},
                        \qquad |f|\le1.                            \tag{4}
$$
The error vanishes at fixed $P$. These computations also explain the particular threshold in (2). There is no assumption of a ground-state norm bound or an $L^2$ comparison constant for the two endpoints of an open cylinder.

## 3. Removing the zero atom at fixed volume

Keep $P$ fixed. For every centered bounded sequence $f=f_D$ with uniformly bounded sup norm, the spectral measures of $H$ in $f$ are supported on $[0,n]$. In any weak limit (4) applied to a fixed polynomial in $H$ times $f$ implies support in $\{0\}\cup[\Gamma,n]$. Indeed the sup norms of these tests are uniformly bounded at fixed degree and fixed $P$, since $\|H\|_{\infty\to\infty}\le2n$. Thus the limiting integral of $x(x-\Gamma)$ against the square of any polynomial is nonnegative. Approximation on a compact interval gives the assertion.

No atom at zero is possible here. Otherwise take $a_D\to\infty$ slowly along a witnessing subsequence so that $g=e^{-a_D H} f$ still has squared norm bounded away from zero. To justify the choice, first take the limit at every fixed integer $a$, using the function $e^{-2ax}$, and then diagonalize. The sup norm does not increase under this semigroup and $h(g)\le\|f\|^2/a_D$. Let $P_E$ and $P_O$ be conditional expectation onto the even and odd cuts respectively. Each is the product of the commuting updates on the opposite parity, since the conditional spins on that parity are independent. Therefore
$$
     \|g-P_Eg\|^2+\|g-P_Og\|^2\le h(g)\longrightarrow0.
$$
The bounded functions $P_Eg$ and $P_Og$ on the two disjoint lists now agree in squared mean. By (3) of the cut law theorem their variances vanish. Both are centered, which contradicts the norm of $g$. In particular
$$
                    \Gamma\|f\|^2\le h(f)+o_{D;P}(1)              \tag{5}
$$
for every centered uniformly bounded sequence. This step uses no constants uniform in $P$ from the cut law theorem. It would fail if all that were known in (2) were convergence of the defect after also taking $P\to\infty$.

## 4. A two-parity improvement

For an even-cut function $f=P_E f$, write $g=P_O f$, $r=P_E g=R f$, $R=P_E P_O P_E$. We have
$$
     h(g)\le2(\|f\|^2-\|g\|^2),\qquad
     h(r)\le2(\|g\|^2-\|r\|^2),\qquad
     \langle g,Hr\rangle=0.                                       \tag{6}
$$
To prove the first inequality decompose $f$ orthogonally by the commuting even-site projections $P_j,Q_j$. The component indexed by a subset $S$ of even sites uses $Q_j$ precisely at $j\in S$. The empty component is $g$. For an odd site $i$, the projection $Q_i$ kills $f$ and commutes with all the even updates except possibly its two neighbors. Hence $Q_i$ kills $\prod_{j\ {\rm even},\,j\ne i\pm1}P_j f$. This product is $g$ plus the components for $\varnothing\ne S\subset\{i-1,i+1\}$. Bounding $Q_i$ by one shows that $\|Q_i g\|^2$ is at most the sum of the squared norms of these latter components. A given nonempty $S$ occurs for at most two odd sites. Even residuals of $g$ vanish. Sum to get the first inequality, then interchange parities. The last identity follows because every site residual kills at least one of $g,r$.

For a centered uniformly bounded even-cut sequence take any weak limit $\rho$ of the spectral measures of $R$ in $f$. Apply (5) to $r+a g$ for real $a$, first replacing $f$ by $p(R)f$ with any fixed polynomial $p$. From (6) and $\langle g,r\rangle=\|r\|^2$,
$$
 \int |p(x)|^2
   \Big[\Gamma\big((1+2a)x^2+a^2x\big)-2(x+a^2)(1-x)\Big]\,d\rho(x)
       \le 0 .
$$
The bracket is nonpositive on the support, for every $a$. At a support point $x>0$ take $a=\sqrt x$. Cancelling gives $\Gamma x\le2(1-\sqrt x)$, or
$$
          \operatorname{supp}\rho\subset[0,b^2],\qquad
          b=\frac{2}{1+\sqrt{1+2\Gamma}}<1.                        \tag{7}
$$
For an arbitrary centered bounded test, its projection onto the even cuts has the same positive spectral moments of $R$. Thus (7) holds for it too. Keeping both parities in this argument improves the small-$\Gamma$ rate over a bound by the matrix of later neighbors alone.

## 5. Returning to ordinary local readings

Fix a bounded real local $F$ of modulus at most one and form $G=(1-U_0^2)F/2$ with the shifts away from the facing reflection plane. This has mean zero by the actual periodic law. At a fixed physical delay $t$ large relative to $\ell$, compare $G$ with the reflected copy $G'$ at this delay. First replace both by their conditional expectations $f,f'$ given the entire cut list. These are still bounded by one and centered. Their pairing is unchanged. Indeed the intervening fine spacetime strips are conditionally independent bridges given all cuts, and the two readings involve disjoint sets of strips. Each conditional mean uses only the cuts bracketing or within the time support of the corresponding reading, regardless of the spatial support.

For clarity take a fixed $\varepsilon>0$, so all cut spacings are at most $\ell+\varepsilon$ for sufficiently large $P$ and fine meshes at that $P$. Each support is enlarged by at most one spacing at each end. Each alternating projection onto all cuts of one parity extends the current cut support by at most one position since the resampling law (1) uses just the adjacent cuts. Whenever the cut supports are disjoint, integrating an entire parity in the first test preserves the pairing with the second. This follows by conditional independence of the updated cuts given the others. Consequently
$$
       \langle f',R^j f\rangle=\langle f',f\rangle
                \qquad \text{if } (2j+5)(\ell+\varepsilon)\le t ,
$$
as $R^j$ uses at most $2j+1$ parity stages. Require also the long remaining gap on the circle to be at least $t$, which holds eventually for each fixed $t$.

Use the largest such $j$ and the polynomial $T_j(2x/b^2-1)/T_j(2/b^2-1)$, whose value at one is one. Equation (7), applied first at fixed $P$ and degree, bounds the limiting norm of the filtered $f$ by $2\exp[-2j\,\operatorname{arcosh}(1/b)]$. This therefore bounds the absolute pairing in the ordered upper limits. In transfer notation the pairing is the integral of
$$
             \tfrac14(1-e^{-2E})^2 e^{-tE}
$$
against the positive reflected spectral measure at zero delay for $F$, with $E$ the signed energy difference. This identity is at the original fine period, before conditioning. On $[u,v]\subset(0,m)$ the multiplier is bounded below by $\tfrac14(1-e^{-2u})^2 e^{-tv}$. Take $\varepsilon$ small enough that $v<\operatorname{arcosh}(1/b)/(\ell+\varepsilon)$ and then send the fixed integer $t$ to infinity. The spectral weight in that interval vanishes. This proves (3) with no change to the bare coefficient or the measurement volume.

The test with $k=2$ is implied by a mean-zero correlation bound below $1/2$ between the two internal cuts given their two bounding cuts, allowing a mesh-vanishing exceptional probability at each fixed $P$. For this implication, the two weights agree. In each conditional law the sum of the two update residuals is bounded below on centered functions by one minus the correlation bound. Indeed the two single-variable projection ranges on centered functions have cross inner products bounded by that correlation times the norms. The norm of their projection sum is at most one plus the correlation, by applying this estimate to the addition map on their direct sum. Squaring the residual sum gives (2) there. A discarded conditional law costs at most a fixed constant for a bounded test. The general $k$-window inequality need not be approached through this particular pair bound.

