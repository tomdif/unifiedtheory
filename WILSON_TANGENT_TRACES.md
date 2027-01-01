# From a contraction on excitations to the whole thermal trace

24 December 2026 AST · Proof for review · [Square-sector bounds](WILSON_SQUARE_TANGENT.md) · [Cubic Fisher criterion](WILSON_CUBIC_FISHER.md) · [Complex strip](WILSON_FISHER_SOURCE.md)

## 1. A finite-volume bound

Use the same ordinary or electric-neutral Wilson $SU(2)$ spaces as in the cubic criterion, spatial cube of side $N=4n$, $n\ge1000$, $m=3N^3$. For the analytic transfer at $|z|\le0.096$, let $\Lambda$ be its leading eigenvalue continued from zero. For **every** integer $t\ge 2n$,
$$
        \boxed{\qquad
           \left|\frac{Z_t(z)}{\Lambda(z)^t}-1\right|
                    \le 2m\left(\frac{|z|}{3.5}\right)^{4t}.
                   \qquad}                                      \tag{1}
$$
In particular $Z_{2n}^3+Z_{3n}^2$ has no zeros on this disk. This estimate has the exponential rate of the [individual modulus bound](WILSON_SQUARE_TANGENT.md#1-conclusions) and an explicit prefactor linear in the spatial volume. Controlling only the second eigenvalue would not justify summing over infinitely many excited levels.

In §5 this improves the sufficient width condition of [the two-clock result](WILSON_CUBIC_FISHER.md) from $16n e^{-D}\ge6.4$ to $28n e^{-D}\ge6.4$ on its specified strip. The remaining hypothesis on zeros away from strong coupling is open.

## 2. A trace interpolation inequality

Suppose a Hilbert space is a countable orthogonal sum of finite-dimensional blocks indexed by $j$, with block dimensions $d_j$. Equip it also with an equivalent norm $\|\cdot\|_*$ such that arbitrary scalar phases on the blocks are isometries, and the coordinate projections are contractions. Let $P_j$ denote the block projections. Assume $\|B\|_*\le q$ in the corresponding operator norm, and take $W=\sum_j w_jP_j$ with $w_j\ge0$ trace class. Then for integers $t\ge1$,
$$
                   |\operatorname{Tr}(W B)^t|
                          \le q^t\sum_j d_j w_j^t .                \tag{2}
$$
Here and below the trace is taken **after** raising the operator to the indicated power. There is no equivalence constant in (2).

On finitely many blocks assume all weights positive and consider
$$
               f(z_1,\ldots,z_t)=\operatorname{Tr}
                         (W^{z_1}B\,W^{z_2}B\cdots W^{z_t}B).
$$
The supremum of $|f|$ over all imaginary parts is log convex in the real vector by the three-lines theorem applied along straight lines. More explicitly, putting the complex strip parameter on the line through two real vectors and adding fixed imaginary parts bounds the value at every intermediate point by the same geometric mean. Boundedness on each closed strip follows from the finite list of weights. At any permutation of $(t,0,\ldots,0)$ in the real parts, cyclicity and phase isometry reduce the upper estimate to
$$
              |\operatorname{Tr}(W^t A)|\le q^t\sum_j d_j w_j^t,
                         \qquad \|A\|_*\le q^t .
$$
Indeed the compression to a block has spectral radius at most $q^t$, so its trace is bounded in absolute value by $d_jq^t$. Average the $t$ real vectors to get $(1,\ldots,1)$. Zero weights follow by a limit. In infinite dimension first truncate $W$ to finitely many blocks and compress $B$ to their sum. That compression is contractive in operator norm by averaging signs outside the selected sum. Its power trace agrees with the full trace with the truncated $W$, by the finite-rank range. Pass to the limit by trace-norm convergence of $W$ and Hilbert boundedness of $B$.

The proof also permits a different bounded operator at each slot, with the product of their norm bounds replacing $q^t$. It applies to unconditional sums of blocks with arbitrary internal norms whenever working on a finite list. No entrywise matrix majorization is necessary.

## 3. Reserving part of the kinetic multiplier

Use the [nilpotent excitation coordinates](WILSON_EXCITATION_FLOW.md#2-coordinates-on-the-vacuum-chart) for the transfer with the kinetic factor after the spatial multiplication. Dividing by nonzero scalar one-link factors and moving a half multiplication across the transfer preserve the normalized power sums. At a fixed finite volume the projective derivative at the fixed ray is similar by a bounded invertible operator to the transfer divided by $\Lambda$ on the quotient by that ray. Equivalently the full operator is block triangular for the invariant ray and any complement, so the left side of (1) is the modulus of the derivative's power trace. This applies to the neutral restriction since the chart commutes with the center flips and its fixed point is invariant.

Let $\mathcal L$ be the derivative of the **spatial step alone**, evaluated at this fixed point. The kinetic step sends every exact-support coefficient to the tensor product of its single-link multipliers. The derivative is the same linear map. Use
$$
              \kappa_0=1/40,\qquad
   k_j=I_{j+1}(z)/I_1(z),\quad j\ge1,
$$
with label zero assigned multiplier one. Replace the nontrivial kinetic multipliers temporarily by $\kappa_0$ times their complex phases (phase one at a zero), and call the composition with $\mathcal L$ the operator $B$. The [return bound of the square calculation](WILSON_SQUARE_TANGENT.md#6-transfer-and-spectrum) yields
$$
        \|B\|_* \le q=1.69\,\kappa_0^4,\qquad
                        \|\cdot\|_*=\max(L,100Y).                 \tag{3}
$$
The letters $L,Y$ here denote that note's tangent sums on low and high exact supports at the starting weight $1.04$. This norm is equivalent to the Hilbert norm at fixed volume. It admits independent phases on the finer blocks indexed by full link labelings in the gauge subspace since within each support the norm is Hilbertian. Crucially the derivative bound there is uniform on the starting ball **before** the kinetic step. The fixed point need not be fixed by the temporary choice of multipliers. The original input lies in the ball by that same calculation.

The actual derivative is $WB$ with
$$
       w_{\mathbf j}=\prod_{i:j_i>0}|k_{j_i}|/\kappa_0
$$
on each nonconstant labeling. These blocks are finite dimensional with dimension at most $\prod_i(j_i+1)^2$, also after neutral restriction. The one-link Bessel bound in [the Fisher note](WILSON_FISHER_SOURCE.md#2-small-complex-couplings) gives, for $r=0.096$,
$$
 A=\frac{1-r^2/8}{(1-r^2/12)(1-r^2/4)},\qquad
 b=10 A |z|\le0.962,\qquad
                       |k_j|/\kappa_0\le b\,40^{1-j}.              \tag{4}
$$
In fact each ratio $I_{l+1}/I_l$ for $l\ge1$ is bounded by $|z|A/(2(l+1))\le b/40$. The product starts at $l=1$. This proves (4) and trace class of $W$ at each finite volume.


## 4. Counting the diagonal weights

Every nonconstant gauge-invariant support contains a cycle and has no vertex of occupied degree one. The only supports with fewer than six links are the $m$ elementary squares. At a bivalent vertex the two labels must agree and the invariant space has dimension one. Thus each square has a single state per common positive label. Its total contribution in (2) before the factor $q^t$ is at most
$$
                  b^{4t}/(1-40^{-4t}).
$$
For larger supports bound a single occupied link with unrestricted dimension by
$$
              \sum_{j\ge1}(j+1)^2(b\,40^{1-j})^t
                                      \le 5 b^t .
$$
For example $(j+1)^2\le4^j$ and $t\ge2$ suffice. Bound the number of supports of size $k$ by $m^k$. The part of the diagonal sum from $k\ge6$ is at most
$$
              \frac{(5m b^t)^6}{1-5m b^t}\le\frac12 m b^{4t}.
$$
Indeed $5m(0.962)^{2n}\le1/2$ and $5^6 m^5(0.962)^{4n}\le1/4$ for $n\ge1000$. Check at $1000$ and use $m=192n^3$ to see each decreases. These estimates include the trivial $b=0$ case directly. The whole diagonal sum is at most $2m b^{4t}$. From (2)–(4) and the rational inequality $1.69(7A/8)^4<1$, we obtain (1).

## 5. A larger exponent for the two clocks

Set
$$
 h=11/(6\pi),\qquad \kappa=\pi/(2h),\qquad
 \Omega=\{|\Im w|<h\},\qquad
 \psi(w)=w+\frac a2\log(1+w^2/100),\quad 0\le a\le1,
$$
with the analytic branch at zero. Use the [cubic mixture](WILSON_CUBIC_FISHER.md) in the $w$ coordinate. Remove its zeros with the convention there, and measure the Poincaré length $D$ of $[0,X]$ in this punctured strip, with target coupling $B=\psi(X)$. For $X\ge r_0=0.09595$ and $n\ge1000$ we claim
$$
 \boxed{\qquad 1-\mathcal P_{2n}\le
                  \frac{30\delta_*}{1-\delta_*},\qquad
            \delta_*=\tanh(D/2)^{14n} .\qquad}                    \tag{5}
$$
Thus $28n e^{-D}\ge6.4$ suffices for (3) of the cubic note in the ordinary case. For example $4n\ge(32/35)e^{\kappa X}$ suffices with no removed points. With points present one can use the same upper bound on $D$ as in §4 of that note. This improves the strength of the estimate on the excised domain. The Taylor order at zero is unchanged.

**Controlling the target disk coordinate.** For $|z|\le0.096$, let
$$
       \epsilon=2m(0.096/3.5)^{8n}.
$$
By (1), $U=Z_{2n}$ and $V=Z_{3n}$ divided by $\Lambda^{2n}$ and $\Lambda^{3n}$ respectively are within $\epsilon<1/1000$ of one. Thus for $R=V^2/U^3$,
$$
       |R-1|\le \frac{5\epsilon+4\epsilon^2+\epsilon^3}
                              {(1-\epsilon)^3}\le6\epsilon .
$$
The mixture has no zero there. With $\lambda$ the root ratio from the cubic proof, $c=(\lambda+\lambda^{-1})/2$ obeys $R=27(1-c)/(2(1-2c)^3)-1$ by analytic continuation. The starting value $c_0$ is in $(-0.61,-0.60)$. On $|c-c_0|\le1/20$ the derivative at the center satisfies $R'(c_0)>4$, and
$$
                 |R''(c)|\le\frac{27(36+24\cdot0.66)}{2(2.1)^5}<18.
$$
Here derivatives refer to the rational function of $c$. Taylor's formula along a segment gives $|R-1|\ge3|c-c_0|$ in that disk. Continuity prevents exit, since $6\epsilon<3/20$. The local inverse $\lambda=c+i\sqrt{1-c^2}$ has derivative bounded by $1+0.66/\sqrt{1-0.66^2}<2$. Consequently $|\lambda-\lambda_0|\le4\epsilon$. The open disk of radius one about $\lambda_0$ misses $0,1$, and the target cover has a holomorphic inverse branch on that disk taking $\lambda_0$ to zero. Schwarz's lemma on this branch gives $|g|\le4\epsilon$ on the initial lift. This uses a disk where the roots are ordered from zero.

**Comparison on the source disk.** On $|w|\le r_0$ one has $|\psi(w)|<0.096$ by the logarithm series. Let $\chi$ be the source disk cover based at zero of the punctured strip. The closed inner disk $|w|\le r_0$ has a univalent inverse branch based at zero since a neighborhood is free of punctures. On the boundary of this lifted disk, with $\xi$ the source disk coordinate,
$$
     |\xi|\ge|\tanh(\kappa\chi(\xi)/2)|\ge\tanh(\kappa r_0/2).
$$
The first inequality is Schwarz's lemma into the full strip, the second the [circle comparison](WILSON_FISHER_SOURCE.md#3-from-3-to-1). The explicit slack is
$$
    4\log(3.5/0.096)-7\log\coth(\kappa r_0/2)>0.0176,\qquad
             \log(8m)\le2n\cdot0.0176 .
$$
The second inequality follows at $n=1000$ and then by differentiation. Thus $4\epsilon\le|\xi|^{14n}$ on this inner boundary. Apply the maximum principle to $g(\xi)/\xi^{14n}$ on the exterior in the source disk. On circles of radius $s\uparrow1$ its modulus is at most $s^{-14n}$. Since $|\chi(\xi)|=X\ge r_0$ at the endpoint of the lifted segment, we obtain $|g(\xi)|\le|\xi|^{14n}\le\delta_*$. The remainder of [the cubic argument](WILSON_CUBIC_FISHER.md#3-two-disk-covers-and-an-explicit-constant) proves (5).

The complex neighborhood at zero and the bound (1) are at fixed mesh. The punctured-strip estimate still depends on the locations of actual Wilson zeros for large positive real couplings. It does not show that $D$ is small enough along a continuum trajectory.


## 6. Reproduction

The [verifier](scripts/wilson_tangent_traces.py) checks the rational kinetic and counting constants, encloses the logarithmic slack by 192-bit Arb arithmetic, and runs 4,500 exact weighted-norm examples of (2). [Saved record](data/wilson_tangent_traces.json). The [Lean file](UnifiedTheory/Audit/WilsonTangentTraces.lean) checks 15 finite deductions with the analytic estimates as inputs. [Axiom audit](scripts/CheckWilsonTangentTraces.lean).
