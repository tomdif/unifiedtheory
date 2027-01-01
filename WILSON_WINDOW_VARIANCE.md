# A finite window test with a qualitative condition on larger windows

27 December 2026 (New York) · Proof for review · [Exterior prediction](WILSON_EXTERIOR_MEMORY.md) · [Single-link memory test](WILSON_TYPICAL_PATCH.md) · [Cut method](WILSON_BUFFER_GAP.md) · [Selected fields](WILSON_LOCAL_TO_SELECTED.md)

## 1. The two inputs

Use the ordinary periodic four-cubes of the [exterior estimate](WILSON_EXTERIOR_MEMORY.md), with the same hypotheses including S17. Divide the starting vertices into physical unit cubes of $D^4$ sites. Index a cell by $i\in(\mathbb Z/P)^4$ and group the four outgoing links of every vertex with its cell. Let $P_i$ be conditional expectation given the complement of cell $i$, and $Q_i=1-P_i$. Work in the true finite $L^2$ space, put
$$
        H=\sum_i Q_i,\qquad h(f)=\sum_i\|Q_i f\|^2=\langle f,Hf\rangle .
$$
The updates resample the entire interior list, retaining all action terms that involve that list. All comparisons below are **averaged over the actual exterior law**. Write $o(1)$ for errors tending to zero in the mesh-then-period upper limits with each physical window fixed. No bound over the worst exterior is imposed.

**Quantitative input at one size.** Choose one integer $k\ge2$. On $J=\{1,\ldots,k\}^4$ put
$$
     w_j=\prod_{\alpha=1}^4\sin(\pi j_\alpha/(k+1)),\quad
     H_J=\sum_{j\in J}w_jQ_j,\qquad
     c=\cos(\pi/(k+1)),\quad A=c^2 .
$$
Use the same notation on translates. Suppose for $|f|\le1$ that
$$
 \boxed{\displaystyle
  \|H_J f\|^2
          \ \ge\ \lambda\sum_{j\in J} w_j^2\|Q_j f\|^2-o(1),
      \qquad \lambda> (1-c)(1+9c)=:\epsilon_k .}                  \tag{1}
$$
Uniformity for every bounded local family and fixed translates in its vicinity suffices. Local means supported in a box of fixed physical size, including functions varying with the cutoff. The weights are **squared** on the right. For $k=64$, $\epsilon_k<.01167$. No condition at other sizes with this numerical threshold is needed.

**Qualitative input.** For each fixed physical cube $W$ centered on the reading, let $P_W$ integrate its interior conditional on the exterior. Take cell-aligned cubes with increasing integer radii. Suppose
$$
 \boxed{\displaystyle
  \lim_{a\to\infty}\limsup_{\rm ordered}
    \sup_{\substack{|f|\le1\\h(f)\le 1/a}}\|(1-P_W)f\|_2=0
                                  \qquad\text{for each fixed }W .} \tag{2}
$$
There is no uniformity in $W$. For example, any inequality
$$
       \|(1-P_W) f\|_2^2
             \le C(W,\delta) \sum_{i\in W}\|Q_i f\|^2+\delta+o(1)
                     \qquad (|f|\le1)
$$
for each $\delta>0$ suffices, with **arbitrary** finite constants. In (2) it even suffices to test $f=e^{-aH}G$ for the differences in §3. This input concerns equilibration inside a fixed physical region. It is not implied just by positivity at each finite cutoff.

Under (1)–(2) the bounded local spectral threshold on the original cubes is at least
$$
 \boxed{\displaystyle
    \sigma=\operatorname{asinh}(\sqrt{\Gamma}/17)>0,\qquad
            \Gamma=(\lambda-\epsilon_k)/A.}                       \tag{3}
$$
With the assumptions of [the passage to the selected fields](WILSON_LOCAL_TO_SELECTED.md) this is a gap of that Wightman theory. The proof does not presume a uniform fine heat-bath gap or even a lower bound on the smallest nonzero finite-volume eigenvalue of $H$. The two inputs are open on the refining sequence.

## 2. From the window to local spectral measures

Every plaquette uses starting vertices among $x,x+e_\alpha,x+e_\beta$. Thus distinct cells sharing a term have offset $\pm e_\alpha$ or $e_\alpha-e_\beta$, $\alpha\ne\beta$. This is a list of eight and twelve offsets respectively. At every other nonzero separation the two projections commute since the two cells are conditionally independent given all others. In particular their residual pairing is nonnegative.

For a local bounded $f$ write $V_u=\sum_i\langle Q_i f,Q_{i+u} f\rangle$, using real functions or real parts. Then $V_0=h(f)$, $|V_u|\le h(f)$ and $\sum_u V_u=\|Hf\|^2$. Sum (1) on all translates and divide by $\sum_j w_j^2$. Only a bounded number of translates meet the support, so additive errors remain $o(1)$, also after scaling the sup bound by a fixed number. This gives
$$
              \lambda h(f)\le \sum_u a(u)V_u+o(1)
$$
where $a(u)$ is the normalized autocorrelation of $w$ extended by zero. For $P>2k$ one can use shortest periodic representatives. The coefficient factors over the four axes. On one axis the coefficient at offset one equals $c$ by the sine recursion with zero endpoints. The coefficient at offset two is at most $c^2$. Indeed, with $\phi=\pi/(k+1)$ and one-dimensional squared norm $(k+1)/2$, multiplying the same recursion by the next sine and summing gives
$$
       a_1(2)=2c^2-1+\frac{2\sin^2\phi}{k+1}\le c^2 .
$$
It is nonincreasing for nonnegative offsets, by writing the two symmetric unimodal lists as positive mixtures of indicators of centered intervals and counting overlaps. Thus $a(u)\le A$ at all commuting nonzero offsets and equals $A$ on the twelve possible two-coordinate noncommuting offsets. Only the diagonal and the eight axis neighbors can cost an error. Consequently
$$
 \lambda h(f)\le A\|H f\|^2+[1-A+8(c-A)]h(f)+o(1),
       \quad\text{so}\quad
 \|Hf\|^2\ge\Gamma\,h(f)-o(1).                                     \tag{4}
$$
For the numerical example use $1-c\le\pi^2/(2\cdot65^2)$, $\pi<3.1416$ and monotonicity of $x(10-9x)$ on $[0,1/2]$.

The scope of (4) is local. To use it, fix a bounded local sequence $f$. Every fixed polynomial in $H$ applied to $f$ remains bounded and local uniformly in the cutoffs. Indeed $\|Q_i\|_{\infty\to\infty}\le2$, and it enlarges the support of a function meeting $i$ only by adding the at most twenty neighbors of $i$. For support initially in $b$ cells, counting the nontrivial ordered words gives
$$
           \|H^n f\|_\infty
              \le \|f\|_\infty\,2^n\prod_{j=0}^{n-1}(b+20j).
$$
The associated positive spectral measures in $f$ have a common finite exponential moment for small enough positive exponent. This follows from the power series and ratio test on the displayed estimate for $\langle f,H^n f\rangle$.

Along any joint sequence realizing the ordered estimates, take a weak limit $\xi$ of these measures, passing to a further subsequence. All polynomial moments converge. Applying (4) to $p(H)f$ gives
$$
                   \int x(x-\Gamma)|p(x)|^2 d\xi(x)\ge0 .
$$
Polynomials are dense in $L^2((1+x^2)d\xi)$ because of the exponential moment. Indeed a function orthogonal to them induces a finite signed or complex measure with an analytic bilateral Laplace transform near the imaginary axis, all its derivatives zero at zero. The identity theorem and uniqueness of the Fourier transform give zero. By approximation $\xi$ is supported on $\{0\}\cup[\Gamma,\infty)$. The argument applies to ordered limits by diagonal extraction for the countably many moments, approximations and fixed-window inequalities used here. It leaves open a possible atom at zero.

## 3. Excluding the atom

Fix the difference $G=2^{-8}(1-U_0^2)^8F$ of the [exterior estimate](WILSON_EXTERIOR_MEMORY.md) and write $g_a=e^{-aH}G$. This is bounded by one because the exponential is the semigroup of conditional resampling at rate one in each cell. At finite volume one can see this by expanding the exponential of $\sum P_i$ with the compensating constant. Spectral calculus gives
$$
                 h(g_a)\le \sup_{x\ge0} x e^{-2ax}\le 1/a.
$$
For a fixed large window containing the cube of radius $s$, split the pairing at $P_W$. By (2) and the exterior bound,
$$
   \limsup_{a\to\infty}\limsup_{\rm ordered}
      \langle G,e^{-aH}G\rangle
            \le \limsup_{\rm ordered}\|P_WG\|_2\le C_w s^{-1/2}.
$$
Let $s$ tend to infinity. Thus the limiting spectral measure in $G$ has no atom at zero. This uses the physical window first at fixed size, with no growing-window input in (2).

The same holds after a fixed finite sequence of local updates on $G$. Each change is a term $Q_i v$ up to sign with bounded $L^2$ norm of $v$. For the spectral projection $E_H([0,\delta])$,
$$
       \|E_H([0,\delta])Q_i v\|\le\sqrt\delta\,\|v\|
$$
by $Q_i\le H$ and taking adjoints. A bounded number of such changes thus leaves the limiting zero mass unchanged, by testing against shrinking neighborhoods of zero. Together with (4) this proves
$$
                  \Gamma\|f\|^2\le h(f)+o(1)                      \tag{5}
$$
for the local iterates just described. Linear combinations with fixed coefficients also work. If some cutoffs require different indices, only a bounded number of positions close to the support is involved.

## 4. Propagation and rate

Use a product $S$ of the projections $P_i$, updating as a function operator first all cells of even time index then all of odd time index. Within each group take the eight spatial parity classes in any fixed order. The physical period is divisible by four. The projections within each class commute and sample their cells independently given the complement. Thus a fixed number of sweeps and reverse sweeps on a local bounded function uses only a bounded number of nontrivial updates. Each elementary class can extend support by at most one cell on each axis.

As in [the block projection proof](WILSON_BUFFER_GAP.md#4-transfer-and-physical-rate) let $b_j$ be the $L^2$ norm removed at update $j$. Then $\sum b_j^2=\|f\|^2-\|Sf\|^2$. The residual at $i$ vanishes immediately after updating $i$. Subsequent commuting projections cannot increase it, and a noncommuting projection increases it by at most $b_j$. The matrix of later noncommuting neighbors within a time parity has at most twelve entries in each row and column (six spatial axis and six spatial difference offsets). Between the two parities there are at most eight (two temporal axis and six mixed offsets). Taking the norms on the two groups separately gives
$$
    h(Sf)\le
    \left\|\begin{pmatrix}12&8\\0&12\end{pmatrix}\right\|^2
                    (\|f\|^2-\|Sf\|^2)
              \le 17^2(\|f\|^2-\|Sf\|^2).
$$
The matrix norm is $4+4\sqrt{10}<17$. Put $R=S^*S$ and $u=17^2/(17^2+\Gamma)$. Apply (5) to $Sf$ with $f=R^jG$ at each fixed $j$. Every limiting spectral measure $\zeta$ of $R$ in $G$ satisfies
$$
                      \int x^{2j}(x-u)\,d\zeta(x)\le0 .
$$
Therefore $\zeta$ is supported on $[0,u]$. Positive mass on $[u+\delta,1]$ would dominate the contribution of $[0,u]$ as $j\to\infty$.

For a reflected copy $G'$ separated from $G$ by free physical time $t$ on both sides or more, $\langle G',R^jG\rangle=\langle G',G\rangle$ when $2j+4\le t$. Indeed, in the product for $R^j$ there are at most $2j+1$ consecutive time parity groups after merging equal parities. Each group extends support by at most one time cell since no two distinct time layers of the same parity share an interaction. The allowance of three additional cells covers rounding and endpoints. Every update touching the current support then leaves $G'$ fixed and preserves the pairing. Choose $j=\lfloor(t-4)/2\rfloor$ for fixed integer $t\ge4$ and use
$$
                    p(x)=T_j(2x/u-1)/T_j(2/u-1).
$$
The preceding support bound gives
$$
  \limsup_{\rm ordered}|\langle G',G\rangle|
      \le \limsup_{\rm ordered}\|p(R)G\|_2
      \le 2e^{-2j\operatorname{asinh}(\sqrt\Gamma/17)}.
$$
This passage takes the limit at each fixed degree, followed only then by increasing the separation.

For a positive-time $F$, make each difference shift away from the facing plane. In the reflected pairing the positive spectral measure of $F$ at zero delay is multiplied by $2^{-16}(1-e^{-2E})^{16}e^{-tE}$, where $E$ is the signed energy difference. This follows by expanding the two translates at the same finite period. All contributions are nonnegative. On any $[a,b]\subset(0,\sigma)$ the multiplier is at least $2^{-16}(1-e^{-2a})^{16}e^{-tb}$. Sending $t$ to infinity excludes mass in that interval in the ordered limits. This is precisely the hypothesis needed in [the selected-field argument](WILSON_LOCAL_TO_SELECTED.md#1-statement). No implication about the smallest energy of an entire finite-volume transfer is used.

