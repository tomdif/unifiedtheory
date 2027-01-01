# Quantitative estimates for the integrated spin calculation on polynomial supports

27 December 2026 (New York) · Proof for review · [Gauge input](WILSON_STRONG_GAUGE_LAW.md) · [Finite spatial projection](WILSON_FINITE_SPIN_PROJECTION.md)

## 1. Parameters

Use the full four-dimensional ordinary Wilson law and [the integrated conventions](WILSON_INTEGRATED_BOCHNER.md#1-the-operator-and-normalization). Write
$$
 B=\sqrt b,\quad h=1/B,\quad B\le m\le B^{6/5}/3,\quad
          \min\text{ period}>400m,\quad
 s=\lfloor B^{1/100}\rfloor,\quad K=\lfloor s^{1/100}\rfloor,\quad
 A=B^{10^{-9}},\quad n=\lfloor s^{1/20000}\rfloor .
$$
Use the common gauge on side $3m$ and the event $\mathscr G$ of [the uniform tensor estimate (1)](WILSON_STRONG_GAUGE_LAW.md#1-statement). Evaluate stencils in the interior around the support with a buffer much larger than $K$. The ordinary differences are $\delta=1-S$, $S$ forward translation. Put $q=\delta f/h$ in this gauge. The field is supported on the internal links of the middle cube of side $m$ and is zero extended. All physical array norms have weight $m^{-4}$, also on the extension. For the deterministic estimates in this note $f$ need not depend smoothly on the sample. We use $\mathcal E(f)=\|q\|^2+\|f\|^2$.

For a local linear array $T$ in $X,Z$, use its absolute coefficient sum across entries and translates, maximized over its bounded number of output labels. Constants in this note may depend on the fixed numbers of component labels. Convolutions are on a lift or the infinite lattice on zero extensions. All expressions with $f$ are supported inside the lift.

## 2. Tile estimates without a growing Sobolev constant

On $\mathscr G$ the scalar coefficients $X,Z$ are bounded by $C A$ and their squared magnitudes have bounded averages on every $s$-cube of interest. For a fixed component list $f$ write $\bar f$ for its piecewise average on a partition into $s$-cubes of the lifted lattice. The ordinary discrete Poincaré inequality gives
$$
                     \|f-\bar f\|\le C h s\|q\| .
$$
Use all full cubes meeting the support, allowing the zero extension. Thus for any shift $|r|_\infty\le K$ and a link or face component $X_*$,
$$
       \|X_*(\cdot+r) f\|\le C\|f\|+C A h s\|q\| .                    \tag{1}
$$
Indeed use the block mean and the second-moment bound for the first part, and the supremum on the difference. This includes shifted $f$ lists by translation. All constants are uniform in $m$.

If $T$ is a polynomial of degree at most two in the entries at shifts at most $K$ with sum of absolute coefficients at most $a$, let $\bar T$ be the expectation of that polynomial on the infinite transverse Gaussian field and its curl. For any two scalar component labels $i,j$,
$$
 \left|m^{-4}\sum_x f_i(x) f_j(x)(T_x-\bar T)\right|
       \le C a\big(s^{-1/1000}\|f\|^2+
                             A^2 h s\|f\|\|q\|\big).                 \tag{2}
$$
Apply the tensor result to the block means and use Cauchy, the sup bound and the Poincaré estimate on the difference. In particular this can compare quadratic forms of finite filters. A spatial shift at most $r$ in one of the two $f$ factors can be removed at cost at most $C a A^2 h r\|f\|\|q\|$ by telescoping. A linear convolution $T$ of coefficient norm $a$ and range $r$ applied to a product $X_* f$ may likewise be replaced by the filter of $X_*$ with frozen $f(x)$ at cost at most $C a A h r\|q\|$ in array norm.

## 3. Quantitative expansion

Use $\mathcal A,B^0,B^1,W,R,C$ and $q_0$ of [the spin expansion §§1–2](WILSON_SPIN_EXPANSION.md#2-coefficients). In these expressions $C$ with a vector argument is the random quadratic coefficient. Then on $\mathscr G$
$$
 \begin{aligned}
 bH_{1,U}(f)&=\|q\|^2+2\langle q,W f\rangle+
           m^{-4}\sum_x C_x(f_x)+O(h A^3)\mathcal E(f),\\
        \|h^{-1}B_U f-q_0-R f\|&\le C h A^2\sqrt{\mathcal E(f)} .      \tag{3}
 \end{aligned}
$$
Indeed the proof of [the exact expansion with error](WILSON_SPIN_EXPANSION.md#3-expansion-with-a-relative-error) uses just finite products. With the present uniform sup bound the error of a scaled difference is at most $C h(A\|q\|+A^2\|f\|)$ and the leading terms cost at most $C(\|q\|+A\|f\|)$ in norm. The spin terms with two differences carry $O(h A)$, and the leading cubic error after insertion of the ordinary curl is bounded by $C h A^3\|f\|^2$. These estimates prove (3) without invoking compactness at fixed $m/B$.

Using (1) on each coefficient gives the uniform coercivity
$$
 bH_{1,U}(f)\ge c(\|q\|^2+\|G_U f\|^2)-C\|f\|^2,
                    \qquad G_U f=h^{-1}(D_\ell f_i)_{\ell i}.         \tag{4}
$$
The mixed product in (3) costs at most $C\|q\|(\|f\|+A h s\|q\|)$ and the quadratic at most $C(\|f\|+A h s\|q\|)^2$. Absorb by Young and $A h s=o(1)$. The bound on the transported norm follows from its expansion or (1) applied to the discrepancy times the shifted values of $f$.

## 4. Uniform averaging of the errors

Use smooth equivariant and horizontal fields as in [the polynomial concentration estimate](WILSON_POLYNOMIAL_BOCHNER_ESTIMATE.md#1-strengthened-statement), now with $m$ in the range of §1. Normalize $\mathbb E\|f\|^2=1$ and take the polynomial $L^p$ condition there. For the quantitative lower bounds it suffices to consider $\mathcal B_b(f)\le100$ since the proposed quotient bounds are smaller. Then
$$
      \mathbb E\left[\|N\|_{\rm HS}^2+
               \|G_U f\|^2+{\bf1}_{\mathscr G}\mathcal E(f)\right]
                \le C,\qquad N=\nabla^{\rm conf} f .                 \tag{5}
$$
This follows from (4) and the support-independent trivial bound
$|bH_U(f)|+\|G_U f\|^2\le C B^2\|f\|^2$ outside $\mathscr G$. In fact for every fixed $D'>0$,
$$
                      \mathbb E[{\bf1}_{\mathscr G^c}\|f\|^2]
                                                \le C_{D'} B^{-D'}
$$
by Hölder and the arbitrarily high failure exponent. Thresholds can depend on the fixed polynomial condition. Throughout the quantitative calculation all expected errors of the type
$$
    O\left(n^8 s^{-1/1000}
                  +h s A^4 n^{12}\right)
$$
are $O(n^{-1})$ with room to spare, by $n\le s^{1/20000}$ and $A\le C s^{10^{-7}}$. We retain a larger $O(n^{-1/2})$ error for low-frequency spatial tails.
