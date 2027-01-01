# Rectangular rigidity at the borderline vacuum estimate

Research argument · [First scale estimate](WILSON_SCALE_CLOSURE.md) · [Stronger growth theorem](WILSON_SCALE_MARGIN.md) · [Finite checks](scripts/wilson_scale_endpoint.py)

**Result.** In the rectangular setting [K1344](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/sign/thermal_four.md), write $L=L_0e^u$, $W(u)=Z(L,L,L,L)$, $c(u)=Lh(L,L,L)$ and
$$
 G(u)=\exp\!\left(\frac43\int_0^u c(v)\,dv\right).
$$
Here $h(X)$ is the largest bulk-subtracted exponent in $Z(T,X)=\sum_k e^{T\eta_k(X)}$. Exponents count integer multiplicities, $h\ge0$, and $Z$ is invariant under all four axis permutations. The same function and subtraction must work on all rectangles of periods above a fixed reference.

The following strengthens the vanishing-increment test of [the first estimate](WILSON_SCALE_CLOSURE.md#1-statement-and-normalization).
$$
 \boxed{\quad \sup_{u\ge1}\big(G(u)-G(u-1)\big)<\infty
        \quad\Longrightarrow\quad
           \sup W<\infty,\qquad c(u)\to0.\quad}                   \tag{1}
$$
In particular $c(u)\le 3/(4u)$ eventually suffices **including the endpoint**, since then $G=O(u)$ and $G'=(4/3)cG=O(1)$. This is an upper envelope. An actual tail equal to $3/(4u)$ is ruled out by the resulting exponential decay.

By [K1345–46](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/sign/thermal_four.md), (1) gives separation above finitely many low levels on boxes of bounded aspect as in [the first estimate, equation (2)](WILSON_SCALE_CLOSURE.md). Under the field and pressure hypotheses in [§5 there](WILSON_SCALE_CLOSURE.md#5-the-remaining-wilson-input), this excludes an interval $(0,\mu)$ for some $\mu>0$ in the reconstructed local spectrum. The required bound on $G$ for the Wilson trajectory remains unproved.

## 1. Local rigidity lemma

The following argument also works when the spatial level count at a fixed scaled energy tends to infinity. Its normalized version is used in the [growth theorem](WILSON_SCALE_MARGIN.md).

Use any sequence of rectangular families as above and base lengths $L_i$ tending to infinity relative to their respective reference thresholds. Translate the logarithmic coordinate so that $s=0$ corresponds to $L_i$. Write $W_i,c_i$ for the translated functions and
$$
 D_{i,k}(s)=-e^sL_i\eta_{i,k}(e^s L_i,e^s L_i,e^s L_i),\qquad
 P_i(s)=\sum_{D_{i,k}>0}D_{i,k}e^{-D_{i,k}} .
$$
Take arbitrary positive normalizations $M_i$ with $H_i=W_i(0)/M_i\to\infty$. Suppose that for every fixed integer $j\ge1$, eventually
$$
 \sup_{|s|\le j} c_i(s)\le C(j+1)^3/H_i,\qquad
            \int_{-j}^j P_i(s)\,ds\le C M_i(j+1)^3 .              \tag{2}
$$
The constant is independent of $j$. Let $d_i>0$ tend to zero and $\alpha_i$ tend to two, uniformly on compact windows. Both may depend on $s$. Suppose that the following summands are nonnegative almost everywhere and that for every such $j$,
$$
 R_i(s)=\sum_{D_{i,k}>d_i}(\alpha_iD_{i,k}+D'_{i,k})e^{-D_{i,k}},
                   \qquad \int_{-j}^j R_i(s)\,ds=o(M_i).         \tag{3}
$$
The ordered levels use the [one-variable comparison GBR1187](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/transfer/swap_branch.md), with planar subtraction restored as in [equation (7) of the first estimate](WILSON_SCALE_CLOSURE.md#3-transport-when-all-three-spatial-lengths-vary).

Then, locally uniformly on the positive orthant,
$$
 F_i(t,x,y,z)=\frac{Z_i(L_i t,L_i x,L_i y,L_i z)-W_i(0)}{M_i}
                          \longrightarrow 0.                    \tag{4}
$$
The notation $Z_i$ allows the family to vary. The proof uses the clock spectra and symmetry in all four axes. No discrete limiting multiplicities are required in (4).

### Uniform first moments

By the four-axis identity, $W_i'\le4 c_i W_i$ and $W_i'\ge-4P_i$. For $-j\le s\le0$ use the second inequality to bound $W_i(s)$ from above by $W_i(0)+4\int_{-j}^0P_i$. For positive $s$ use the first to get $W_i(s)\le 2W_i(0)$ eventually at each fixed $j$. Integrating both directions now gives
$$
        \sup_{|s|\le j}|W_i(s)-W_i(0)|\le C' M_i(j+1)^4           \tag{5}
$$
with an absolute power and constant independent of $j$.

For $X=(x,y,z)$ put $E_{i,k}(X)=-L_i\eta_{i,k}(L_i X)$. On each compact box of positive lengths the bounds are
$$
 E_{i,k}\ge -C/H_i,\qquad |F_i(t,X)|\le C,\qquad
       M_i^{-1}\sum_k |E_{i,k}| e^{-t E_{i,k}}\le C.              \tag{6}
$$
Here constants may depend on the box. Indeed compare with the shortest spatial side by normalized pressure monotonicity. If all four lengths lie in $[a,b]$ in scaled units, increasing sides from the $a$ cube to the rectangle, or from the rectangle to the $b$ cube, costs at most $((b/a)^4-1)c_i(\log a)$ in log partition by K1347. Use (5) at both cubes, and $W_i(0)/H_i=M_i$. Secants of the convex clock sum on a slightly larger box bound $|\partial_t F_i|$. The terms with $E_{i,k}<0$ contribute at most $C Z_i/(M_i H_i)=O(1)$ in absolute value to the derivative, proving the last bound. By symmetry this also gives equicontinuity on compact boxes. Higher clock derivatives on compact boxes are uniformly bounded by (6) at an earlier clock, with the same normalization. All claims apply at any fixed positive scaled length once $i$ is large.

### How levels move

Between any two spatial shapes in a fixed compact box, $|E_{i,k}|+H_i^{-1}$ is comparable up to a box constant independent of rank. Indeed, use the one-coordinate estimate (7) of the first note with the auxiliary length equal to half the varying side. It gives
$$
          |\partial_x E_{i,k}|\le C(|E_{i,k}|+H_i^{-1})
$$
and likewise in the other two variables. Integrate in both directions. As in that estimate, ordered ranks are present across the box and the functions are locally Lipschitz. There is no identification of eigenvectors.

Consider first ranks in the fixed band $\epsilon\le b_{i,k}=E_{i,k}(1,1,1)\le B$ for $0<\epsilon<B<\infty$. There are $O_{\epsilon,B}(M_i)$ of them by (6). On any prescribed compact box including the unit shape all their energies stay bounded above and bounded away from zero by comparability and (6). On a diagonal window containing the box's side lengths on the log scale, (3) therefore gives
$$
 \frac1{M_i}\sum_{k\ {\rm in\ band}}
       \int_{-j}^j |D'_{i,k}+2D_{i,k}|\,ds\to0.
$$
Indeed the factor $e^{-D_{i,k}}$ is bounded below there, the terms in (3) are nonnegative, and replacing $\alpha_i$ by two costs $o(M_i)$ before division. Integrating $(e^{2s}D_{i,k})'$ gives
$$
 \frac1{M_i}\sum_{k\ {\rm in\ band}}\sup_{|s|\le j}
     |e^{3s} E_{i,k}(e^s,e^s,e^s)-b_{i,k}|\to0 .                 \tag{7}
$$

For rectangular triples apply the same one-coordinate bound at auxiliary length $\delta L_i$ for **fixed** $\delta>0$ below half the shortest scaled side. By (2) and normalized monotonicity the scaled auxiliary vacuum exponent is $O_\delta(1/H_i)$ and the scaled planar slope term is $O(1/H_i)$. Thus on this band
$$
       |\partial_x E_{i,k}|\le
            (E_{i,k}+O_\delta(1/H_i))/(x-\delta)+O(1/H_i).
$$
It follows that $\partial_x(xyz E_{i,k})\ge-C\delta-O_\delta(1/H_i)$, and likewise in $y,z$. Integrate on coordinate segments from the minimum-side cube to the triple and then to the maximum-side cube. Squeeze by (7), sum over the band, take $i\to\infty$ and then $\delta\downarrow0$. Uniformly on the box this proves
$$
 \frac1{M_i}\sum_{k\ {\rm in\ band}}
           |E_{i,k}(X)-b_{i,k}/(xyz)|\to0 .                     \tag{8}
$$
The constants for the $C\delta$ error are independent of $\delta$ by the prior comparability bound.

### A clock identity that cancels arbitrarily many near-zero levels

Take a locally uniformly convergent subsequence $F_i\to F$, available by (6), and put $\Psi(t)=F(t,1,1,1)$. The clock derivative bounds above imply $\Psi$ is smooth, by extraction on successive derivatives. Write $V=xyz$. We claim
$$
          F(t,X)-t F(1,X)=\Psi(t/V)-t\Psi(1/V).                   \tag{9}
$$
Subtract the two sides at finite $i$. The normalizing constants cancel. The result is the sum divided by $M_i$ of
$$
        g_t(E_{i,k}(X))-g_t(b_{i,k}/V),\qquad
                      g_t(r)=e^{-tr}-t e^{-r}.
$$
On a fixed middle band this tends to zero by (8). For $b_{i,k}<\epsilon$, including negative levels, both arguments are $O(\epsilon+1/H_i)$ by comparability. Since $g'_t(0)=0$, subtract the same constant $g_t(0)$ from each term. By (6) the total normalized error is $O(\epsilon+1/H_i)$ from the first moments. For $b_{i,k}>B$, both arguments grow at least linearly with $B$ for large $i$. The uniform bound at an earlier clock in (6) makes the normalized tail tend to zero as $B\to\infty$. This proves (9). The cancellation of the constant part uses the same ordered list at the two shapes, and does not incur an error per nearly zero level.

### Symmetry forces a constant limit

Write $F(t,X)=t B(X)+\Psi(t/V)$ using (9). Fix $y,z$, set $p=yz$, and abbreviate $B(x,y,z)$ by $b(x)$. Exchanging $t,x$ gives
$$
 t b(x)-x b(t)=R(t/x),\qquad
        R(r)=\Psi(1/(rp))-\Psi(r/p).
$$
Setting $x=1$ and substituting back yields $R(t/x)=xR(t)-tR(x)$. Thus $R(rx)=rR(x)+R(r)/x$. Interchanging $r,x$ proves $R(r)$ is a constant multiple of $r-1/r$ for this $p$. For $f(s)=\Psi(e^s)$ and arbitrary $s=-\log p$, the difference $f(s-v)-f(s+v)$ is a multiple of $\sinh v$. Its first and third derivatives at zero agree. Hence $f'''=f'$ everywhere and
$$
                       \Psi(t)=a t+b/t+c_0 .
$$
Absorb $a t/V$ into $tB(X)$. Subtract $c_0$ and the symmetric function $b\,txyz(t^{-2}+x^{-2}+y^{-2}+z^{-2})$ from $F$. The remainder is a multiple of $t$ with the other variables fixed. Symmetry gives this property in every coordinate, so the remainder is $a_0 txyz$ for a constant $a_0$. In particular
$$
    F(e^s,e^s,e^s,e^s)=c_0+4b e^{2s}+a_0 e^{4s}.
$$
By (5) this is bounded by a fixed polynomial in $1+|s|$ on the whole real line. Thus $b=a_0=0$. The value at $s=0$ is zero, forcing $c_0=0$ as well. Every extracted limit vanishes. This proves (4).

## 2. Application to bounded increments

Use [equations (3)–(13) of the first estimate](WILSON_SCALE_CLOSURE.md#2-an-integrality-obstruction-to-growth). If $G$ is bounded its proof already applies. Otherwise $G\to\infty$ and bounded increments give $cG\le C$, $0\le G'\le C$ and $W\le CG$. Use the notation
$$
 D_k=-L\eta_k(L,L,L),\quad P=\sum_{D_k>0}D_k e^{-D_k},\quad
 d=G^{-1/8},\quad \alpha=2+K d,\quad
 N=\sum_k e^{-\max(D_k,d)},\qquad Q=N+\alpha W/4.
$$
Here $K$ is the fixed constant in the individual comparison. The summands of $R=\sum_{D_k>d}(\alpha D_k+D'_k)e^{-D_k}$ are nonnegative almost everywhere on the tail. Keep this cost in the derivative bound. Indeed $N'+R\le\alpha P-d'N$ including the contribution from ties at differentiability points. Thus
$$
      Q'+R\le(4/3+C d)c Q.
$$
Multiplying by $G^{-1}\exp(-C\int^u cd)$ makes the derivative of the product with $Q$ at most minus the product of the same factor with $R$. Since $\int^\infty cd<\infty$ and $Q/W\to3/2$,
$$
       W/G\longrightarrow a\ge0,\qquad \int^\infty R/G<\infty .     \tag{10}
$$
If $a=0$, then $cW\to0$ and the integrality argument (6) of the first estimate bounds $W$. We rule out $a>0$.

For large $H$ take an interval where $G$ runs from $H$ to $2H$. Equation (10), $P\le cW-W'/4$ and $G'=(4/3)cG$ imply on this interval
$$
          \int R=o(H),\qquad \int P=O(H).
$$
Take the first hits from below of $W=m+2/e$ for integers $m\in[1.3aH,1.7aH]$. There are at least $c_1 H$ hits, separated by a fixed positive distance since $W'\le4cW\le C$. All are at distance at least $c_2 H$ from the ends by the same bound and $W/G\to a$.

Choose hits $u_i\to\infty$ such that for every fixed $j\ge1$,
$$
 \int_{-j}^j R(u_i+s)\,ds\to0,\qquad
 \int_{-j}^j P(u_i+s)\,ds\le C_3(j+1)^3
$$
eventually, with $C_3$ independent of $j$. In detail, sum the window integrals over hits for integer radii up to a finite $J$. The overlap for radius $j$ is $O(j+1)$. The number violating any $P$ bound is at most $C H\sum_{j\ge1}(j+1)^{-2}/C_3$. Fix $C_3$ large. For each $J$, the number with the $R$ integral on the largest window exceeding $1/J$ is $o_J(H)$. Increase $H$ sufficiently for each successive $J$.

Apply the lemma with $L_i=L_0 e^{u_i}$ and $M_i=1$. On fixed windows $G(u_i+s)=G(u_i)+O(|s|)$ and $W(u_i)\sim aG(u_i)$, giving (2). In particular at spatial side $L_i$ the three traces $Z_1,Z_2,Z_3$ at clocks $L_i,2L_i,3L_i$ satisfy $Z_m=W(u_i)+o(1)$ for $m=1,2,3$.

Here integer multiplicity is decisive. For $z\ge0$,
$$
      |\mathbf1_{z\ge1/2}-(3z^2-2z^3)|\le 6z(1-z)^2 .
$$
Above the threshold factor $1-3z^2+2z^3=(1-z)^2(1+2z)$. Below it use $3z^2\le6z(1-z)^2$. Apply the estimate to $z=e^{-D_k(u_i)}$ and sum. The number above the threshold differs from $3Z_2-2Z_3$ by at most $6(Z_1-2Z_2+Z_3)=o(1)$. Hence $W(u_i)$ tends to the integers in distance, contradicting the choice $m+2/e$. This proves (1).

## 3. Verification boundary

The [finite record](data/wilson_scale_endpoint.json) checks the symmetry identities, the two clock cancellations, and the trace rounding inequality. The [Lean file](UnifiedTheory/Audit/WilsonScaleEndpoint.lean) covers selected algebraic steps. The continuum arguments, extraction, compactness, level transport and physical estimates have not been formalized. In particular these computations cannot certify the Wilson input to (1).
