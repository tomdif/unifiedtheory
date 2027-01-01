# Finite tori, local color costs and a count near a selected link

29 December 2026 · Proposed proof for review · [Chart estimate](WILSON_FINITE_WILSON_CHARTS.md) · [Color proof](WILSON_STRETCHED_COLOR_CHARGE.md)

## 1. Ordinary finite tori

Let $\mu_\Lambda$ be isotropic four-dimensional $SU(2)$ Wilson theory on an ordinary rectangular torus with $V$ sites and shortest side $M$. Use $B=\sqrt b$, $t_B=B^{1/100000}$, $S=e^{t_B}$, and take
$$
                             M\ge e^{t_B^3}.
$$
This permits, for example, $\log M\asymp b$. On the internal links $F$ of a cube of side comparable to $S^{4/3}$, centered at a marked root, use the untruncated weights and interior gauge action in [the local color statement](WILSON_STRETCHED_COLOR_CHARGE.md#1-statement). For all bounded color triples $c$ with that gauge action, the same bound holds on these finite tori:
$$
 \boxed{\displaystyle
       \sum_{k\in F}w_k\|Q_k c\|_2^2
         \ge\left(\frac{2}{3\pi^2}-o(1)\right)\frac{t_B}{b}\|c\|_2^2
                            -e^{-t_B^3/100}\|c\|_\infty^2 .}        \tag{1}
$$
Indeed use [the finite chart estimate (1)](WILSON_FINITE_WILSON_CHARTS.md#1-result) on a cube of twice the side, giving a cutoff failure at most $e^{-t_B^3/5}$ by translation invariance. The only affected estimates in the proof are the factors $C b^2 L^2\sqrt q$ and $C L^{100}\sqrt q$ times polynomial factors. Each is still at most $e^{-t_B^3/12}$ at sufficiently large $B$. The local Wilson specifications agree. The same result for a list of such triples at different roots follows by summation, including the sum of their squared sup norms in the error.

## 2. Local exponential moments of the failure count

For $2\le D\le S^{3/2}$ write $Y_z=\mathbf1_{B_D(z)}$ for the failure mark of the finite chart result with the cube based at $z$. Set
$$
                 A_D=D^4 S^{50000},\qquad \lambda=(2A_D)^{-1}.
$$
The [finite chart estimate](WILSON_FINITE_WILSON_CHARTS.md#1-result) at arbitrary changes of law and the Gibbs variational formula give
$$
     V^{-1}\log\mu_\Lambda e^{\lambda\sum_z Y_z}
              \le\lambda(e^{-t_B^3/4}+A_D/M).                       \tag{2}
$$
Indeed subtract the entropy per site from $\lambda$ times the expected density of marks, and take the supremum over probability laws. The entropy coefficient remaining is at most $-1/2$. The supremum formula follows immediately by taking the tilted law and the nonnegativity of relative entropy against that law.

For an arbitrary prescribed vertex $x$ and $D\le K\le M/100$, let $Z_K(x)=\sum_{|z-x|_\infty\le K}Y_z$. There is the **local** consequence
$$
       \boxed{\displaystyle
       \log\mu_\Lambda e^{\lambda Z_K(x)}
           \le C K^4\lambda(e^{-t_B^3/4}+A_D/M).}                   \tag{3}
$$
To prove this, contain all the marked cubes in an axis-aligned closed rectangle of side at most $4K+4$, increasing the side by a bounded number if needed. Double the rectangle across a bounding site plane by reflection positivity and Cauchy–Schwarz with the constant. Use successive doublings along each coordinate until the side in each is between one eighth and one half of its ambient period. The number of copies is at least $c V/K^4$. The mark is invariant upon reflecting its cube, since the gauge equation, primitive and magnitude bounds transform by the lattice isometries. Rerooting conjugates all the colors together. Rectangles in each stage have disjoint interiors, and all marked cubes have positive side, so no translated mark is counted twice. Site positivity holds also at odd period in one coordinate. There the opposite wall is a bond wall. Integrating the crossing links there gives the positive product transfer followed by the commuting gauge projection, as in [the periodic mirror argument](WILSON_PERIODIC_MIRRORS.md#5-folding-in-a-chosen-plane). All the tested links are strictly away from that wall in the doubling. The final marked sum is at most $\sum_zY_z$. Apply (2) and divide by the number of copies. This proves (3) without a surface penalty for a box of side $K$.

## 3. Selecting a root using the field

Allow a list $u_i$ with $|u_i|\le2$ for the $4V$ positive links, $E=\sum_i\|u_i\|_2^2>0$, $\log(16V/E)=O(b)$. Take the joint probability on the link and field with density $4V |u_i|^2/E$ relative to uniform link times $\mu_\Lambda$. Its relative entropy is at most $\log(16V/E)$. Write $\mathbb E_u$ for this choice, with $x_i$ the starting vertex of the sampled link. By (3) and the entropy inequality,
$$
        \mathbb E_u Z_K(x_i)
               \le 2 A_D\log(16V/E)
                          + C K^4(e^{-t_B^3/4}+A_D/M).              \tag{4}
$$
The same bound, using the corresponding norm sum, applies to the coefficients $c_i$ from [the critical color argument](WILSON_CRITICAL_LINK_COLOR.md#1-necessary-form-of-the-response) when they obey those hypotheses. For any $K$ between $D$ and $S^p$ for fixed $p$, the second term in (4) goes to zero. Moreover for each fixed $C_1$ the ordinary probability at a prescribed root of exceeding $C_2 b A_D$ marks is at most $e^{-C_1 b}$ for sufficiently large $C_2$. Apply Markov's inequality in (3). This can absorb the indicated selection cost by increasing $C_2$.

In particular with $K=S^{20000}$ and $D\le S^{3/2}$ even the selected expected **fraction** of failed translates near the root tends to zero, uniformly in such $D$. The field may still be selected to put a bad cube precisely at the root. Inequality (4) is a count, and using it as an estimate of a centered probability would lose the very volume factor needed. Also (1) permits an absolute error much larger than $e^{-c b}$, so it cannot on its own replace the [critical-mode input](WILSON_CRITICAL_MODE_EXCLUSION.md#4-a-sufficient-test-at-a-single-marked-link).

