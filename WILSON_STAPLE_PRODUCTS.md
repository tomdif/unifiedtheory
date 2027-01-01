# Mixed staple moments for the magnetic square columns

25 December 2026 (New York) · Proof for review · [Verifier](scripts/wilson_staple_products.py) · [Interval record](data/wilson_staple_products.json) · [Finite algebra](UnifiedTheory/Audit/WilsonStapleProducts.lean)

## 1. Result at a fixed coupling

Keep precisely the feature choices of [the chord estimate](WILSON_CHORD_WALKS.md) on the spatial $6^3$ torus at Wilson $SU(2)$ coefficient $b=1.020$. Write $B_{\rm simple}$ for the uncentered trace of the remaining features in units of $H^2/Z_2$. Then
$$
 \boxed{B_{\rm simple}(|k|<200)\le .04414\quad\Longrightarrow\quad
 U(4;6^3)<.01030\quad\Longrightarrow\quad g_{\rm lattice}\ge .0102 .}
$$
The first hypothesis remains open. The last implication uses the [period calculation](WILSON_WINDING_MOMENTS.md#7-six-cube-propagation-and-an-endpoint-detail) for all spatial sides at least six. There is no continuum conclusion here.

The change from $.01544$ to $.04414$ comes from bounding the magnetic Gram matrices and resetting the scalar parameters in the cubic comparison. We keep the [marked-face calculation](WILSON_MARKED_FACES.md) for the two-face residual, so this version does not require the separate corner certificates in [Route D](mass_gap_swarm_20261221/route_d_rg_bridge/MECHANISM_HUNT4H_LEAPFROG_219_AND_44712_OCTAGON_CLOSURE.md).

## 2. Products around one deleted face

Use the [one-slice notation](WILSON_MAGNETIC_ROWS.md). Set $u=c_1(b)$ with $c_j(r)=I_{j+1}(r)/I_1(r)$, $w=u^4$, $a=2u$, $t=aw$, $\kappa=2t$, $B=b+2\kappa$, and $X=\chi_1$ the full fundamental trace. The magnetic probability $\nu$ has spatial weights
$$
 H_* = v(1+tX)^2,\quad v=e^{bX/2}/(2 I_1(b)/b),\qquad c_*=\int H_*\,dU=1+2ta+t^2(1+3c_2(b)).
$$
Delete any set of $n$ distinct faces. The ratio of deleted to full partition is at most $c_*^{-n}$. Indeed the weight $c_*$ on a modified face is dominated by $H_*$ in character coefficients. Apply [the two successive transfer comparisons](WILSON_MAGNETIC_HEXAGONS.md#3-deletions-in-different-planes) with this constant replacement. This removes the earlier $.94$ restoration price even for four faces in three orientations.

Fix one deleted face $p$. Choose $k\in\{1,2,3,4\}$ of its sides $i$, each belonging to no other deletion. Write $U_{ir}$ for the quaternion from the three-link detour in the $r$-th remaining face through $i$. With $\tau$ the half trace,
$$
 S_i=\left|\sum_{r=1}^3 U_{ir}\right|^2
     =3+2D_i,\qquad D_i=\sum_{r<s}\tau(U_{ir}U_{is}^*).
$$
The following holds for the **full deleted law**. When a prior conditioning has integrated some links, functions of the unintegrated links still have their deleted-law expectations.

For $j=0,\dots,4$, let $I_j$ bound $\mathbb E\prod_{i\in A}D_i$ over $j$ such sides. Use $I_0=1$, $I_1=3R$, with $R$ the second moment bound for a conditional pair mean from [the magnetic recursion](WILSON_MAGNETIC_ROWS.md#4-magnetic-field-moments). For $j\ge2$ expand the product into $3^j$ terms. For each of the $2j$ detours choose one of the following groups.

* Take two consecutive links, or a single link, occurring in no other detour of this term.
* Leave the detour alone.

Require that no plaquette meets two different chosen groups. Each chosen pair has its common interaction intact because it is in the face of one of the three remaining staples. Condition on all other links. The groups are independent under this conditioning. Each appears just once, in one ordered product or its inverse. Multilinearity replaces the ordered group by its quaternion mean. Unitarity and $|\tau(Q)|\le |Q|$ bound the absolute conditional result by the product of mean lengths.

Write $P,N$ for the fourth-moment bounds of a pair and a single in the same recursion, and $E_j=\sinh(j\kappa^2/(2(1-\kappa)))$. Uniform bounds for their mean lengths are respectively
$$
 L_2=\sqrt{.07902+9(B/b)^2\, .02060}+E_6+2\kappa/\sqrt{1-\kappa^2},\qquad
 L_1=c_1(4B)+E_4 .
$$
The first uses the [radius-four second moment inequality](WILSON_WINDING_MOMENTS.md#2-local-inputs) with squared length and dot product at most $9(B/b)^2$. If there are $r$ pairs and $s$ singles use
$$
 \min_{\substack{0\le h\le r,\ 0\le l\le s\\h+l=\min(4,r+s)}}
    (P^hN^l)^{1/4} L_2^{r-h}L_1^{s-l}.
$$
This is Hölder with possible extra factors of one. The verifier enumerates the choices on a reference face, recording nondominated counts and minimizing among available bounds. Unused choices only weaken an upper bound. Add the term bounds and then maximize over side sets. For $M_k=\sum_{j=0}^k\binom{k}{j}3^{k-j}2^j I_j$ we obtain

| $k$ | $I_k$ at most | $M_k$ at most |
|---|---:|---:|
| 1 | .432003 | 3.864005 |
| 2 | .300060 | 15.384267 |
| 3 | .551148 | 65.539459 |
| 4 | 1.704734 | 319.311317 |

## 3. A subtraction for all four choices of degree

Let $T$ be the half trace around $p$ with each selected side replaced by the unit direction of its staple sum and the others left as they are. Assign an arbitrary fixed unit direction at a zero field. Set $m_i=c_1(B\sqrt{S_i})$. We bound the $\ell$-norms of $\prod m_i$ and $T\prod m_i$, for $\ell=2,4$.

Use $m_i^\ell\le h_\ell(S_i)=A+C S_i$ with
$$
       (A,C)=(.04970,.0364)\quad\text{or}\quad (0,.01229),
$$
respectively. Monotonicity and endpoint enclosures on 4096 equal intervals of $[0,9]$ prove both inequalities, using $c_1(x)\le x/4$ for the fourth power on the first interval. Put
$$
 P_k=\sum_{j=0}^k\binom{k}{j}A^{k-j}C^j M_j,\qquad
 Q_k=P_k-3(.39451)(C+A/9)P_{k-1}.
$$
Then
$$
 \mathbb E\prod m_i^\ell\le P_k,\qquad
 \mathbb E |T|^\ell\prod m_i^\ell\le Q_k .                         \tag{1}
$$

Indeed $|T|^\ell\le T^2$. On a distinguished side use $h_\ell(S_1)\ge (C+A/9)S_1$ in the term subtracted with $1-T^2$. Condition on everything except the three middle links of the distinguished side's detours, **including** all links on $p$ in the conditioning data. These middle links are mutually noncofacial, and absent from every other side's detours. Thus $S_1(1-T^2)$ is the squared projection of the sum of three independent transported links perpendicular to a fixed unit vector. Its conditional expectation is at least $3(.39451)$ by the [transverse variance bound](WILSON_MAGNETIC_ROWS.md#4-magnetic-field-moments), also valid with additional deletions. This works when any subset of the other sides uses its own direction.

For clarity, after conditioning we bound the expectation of
$$
 [A+3C-3(.39451)(C+A/9)+2C D_1]\prod_{i\ne1}(A+3C+2C D_i).
$$
Both constant coefficients are positive. Only now replace every mixed expectation of $D$'s by its upper bound. This proves (1) without subtracting an upper estimate for a positive subtrahend.


## 4. Applying the norms to the magnetic columns

Use $Z_p=\sqrt{w}(X_p-a)/(1+tX_p)$ and $z_S=\prod_{p\in S}Z_p$. Denote by $\beta_j$ the norm of $(\mathbb E_\nu z_S z_{S'})_{|S|=|S'|=j}$. After deleting $S\cup S'$ and taking out $w^j$, the single and repeated insertions are
$$
 F^+=(X-a)(1+tX)v,\qquad h=(X-a)^2v .
$$
With $k$ selected sides the [single coefficient and repeated bounds](WILSON_MAGNETIC_PAIRS.md#2-conditional-choices-and-moment-rules) are
$$
 F_k=(3.810,2.433,2.036,1.881,1.817)_k,\qquad
 H_k=(5.800,1.650,1.056,.929,.898)_k .
$$
For $k>0$ at least $1.767$ of $F_k$ comes from the signed degree-one term, since $2(\alpha_1+t\alpha_2)>1.767$ with $\alpha_j$ the coefficients of $(X-a)v$. This means we can set aside $1.767 T\prod_i m_i$, bounding the rest by $.002+(F_k-1.767)\prod_i m_i$ in modulus. The same exponential replacement is used on all selected sides as in the single coefficient bound. By Minkowski, the conditional mean of a single insertion has $\ell$-norm at most
$$
 f_{\ell,k}=.002+1.767 Q_k^{1/\ell}+(F_k-1.767)P_k^{1/\ell},\quad
 f_{\ell,0}=F_0 .
$$
The $\ell$-norm is with respect to the exterior law. The chosen links of different insertions are not joined by any retained face and do not belong to any other insertion. Thus their simultaneous conditional integration factors, and each conditional mean has exactly the norm just estimated. In particular, there is no assertion that the different staple fields are independent.

For $\beta_1$ use $wH_4/c_*$ on the diagonal and $w f_{2,i}f_{2,j}/c_*^2$ elsewhere by Cauchy–Schwarz. The counts of $(4,4),(3,4),(3,3),(2,2)$ are $585,28,24,10$ in every row. The row sum is below $.019051055$.

For $\beta_2$, write $n=|S\cup S'|$. The number of repeated faces is $4-n$ and the number of singles is $2n-4$. Charge $w^2/c_*^n$ times the product of the $H_k$ on repeated faces and the $f_{2n-4,k}$ on singles. This uses exactly the nonzero number of singles as the Hölder exponent when $n>2$. In the [four classes of pairs](WILSON_MAGNETIC_PAIRS.md#3-a-finite-weighted-row-calculation), replaying the same [contact enumeration](scripts/wilson_magnetic_contacts.cpp) gives the matrix of upper row sums to each class in units $10^{-10}$,
$$
 \begin{pmatrix}
 7170841&792357&1071640&1678786\\
 10498503&1388812&1697226&2639364\\
 20270923&2432541&3209329&5026080\\
 82302881&7197550&10789075&29523719
 \end{pmatrix}.
$$
On the positive vector $(64485,100498,191171,1000001)$ each weighted row is at most $37616910$ times its own weight. Thus $\beta_2\le .003761691$. Use [the exponential-moment bound and degree recursion](WILSON_MAGNETIC_DEGREES.md#3-from-degree-two-to-the-other-products) with $R=3.18$, exponent 9 and log moment $22.491422$. For the first five caps $d_i\ge\beta_i/.97796^2$ in [the eigenvalue comparison](WILSON_EIGENVALUE_BUDGET.md#2-scaling-the-actual-compression) this gives
$$
       (d_1,d_2,d_3,d_4,d_5)=(.01992,.003934,.004338,.003594,.002385).
$$

## 5. Revising the cubic comparison

Use $(\sigma_4,\epsilon_4)=(1,.011)$ and $(\sigma_8,\epsilon_8)=(2.15,.013)$ for the [shared-edge calculation](WILSON_EIGENVALUE_BUDGET.md#3-a-shared-edge-costs-very-little-extra). After elimination the first entries exceed $.43065,.25159$ respectively and the determinants exceed $.000995,.000523$. Reweight the two columns of [the magnetic calculation](WILSON_MARKED_FACES.md#4-combined-test) and the corresponding terms of its trace bounds by the new $1+1/\sigma_j+\epsilon_j$ in place of the old factors. The bounds on $J_0/z$, total trace and marked trace become $.020782,.039705,.009019$. Keep $K$ and the [six-link pairs $Y$](WILSON_SIX_PAIRS.md#5-cubic-test) unchanged.

Take the positive comparison vector $\omega=(1,.435,.348,.219,.164,.017,.027,\ldots)$ constant from the seventh entry in [the square calculation](WILSON_EIGENVALUE_BUDGET.md#5-how-a-given-square-degree-contributes). Set
$$
       (p,q,r,t_Y,m)=(.004811,.000477,.014935,.028394,.14998).
$$
The slopes through degree 648 are checked in the verifier. In increasing order use $J_0$, degrees 1 and 2, $K_0$, degree 3, $Y_0$, degrees 4 and 5, then the lower slope $.16$ up to $.31858$. At the ten vertices including zero, $X^3\le Y$ and $.31858^3\le Y+m(.31858-X)$ as in the preceding cubic proof. Use the [same winding split](WILSON_CHORD_WALKS.md#5-combining-the-charges) with $x=.003045/3,\ y=.00231$, since $2(x+y)+.000454+.05/1.67219<m$. Thus under the stated hypothesis, failure would imply
$$
\begin{aligned}
 .01030\le{}&p\cdot.191773+q\cdot.039705+(m-q)\cdot.009019\\
  &+r\cdot.04667+(m-r)\cdot.005960+t_Y\cdot.012044+(m-t_Y)\cdot.002065\\
  &+m\left(.00146+.003352+.007614+\frac{.04414+.000876}{1.67219}\right)
      +3x^2+2xy+y^2<.01030 .
\end{aligned}
$$

~~~sh
python3 -B scripts/wilson_staple_products.py
~~~

The 160-bit and 256-bit replays agree. Lean checks the scalar subtraction, the positive vector comparison, caps, vertices and last arithmetic. The integration, enumeration and interval estimates are separate.

