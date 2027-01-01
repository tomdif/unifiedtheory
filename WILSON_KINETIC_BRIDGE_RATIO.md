# A strict midpoint inequality for the kinetic Wilson transfer

29 December 2026 · Proof for review · [Spin comparison](WILSON_KINETIC_SPIN_GROWTH.md) · [General midpoint test](WILSON_MIDDLE_CUT_PAIRS.md) · [Checks](scripts/wilson_kinetic_spin_checks.py) · [Finite deductions](UnifiedTheory/Audit/WilsonKineticSpinBounds.lean)

## 1. The result

Take a finite product of $SU(2)$ links. Let $X,Y,Z$ be three consecutive observations of the stationary product chain with transition kernel
$$
      K_b(X,Y)=\prod_e
           \frac{\exp(b\,\operatorname{Re}(X_eY_e^{-1}))}{w_0(b)},
        \qquad b>0 .
$$
Its stationary measure is product Haar. This is the kinetic part of the Wilson transfer in temporal gauge, with spatial plaquette coefficient zero. For any square-integrable complex reading $f$ of one cut, let
$$
          D=\mathbb E\operatorname{Var}(f(Y)\mid X,Z),\qquad
          B=\tfrac12\mathbb E|f(X)-f(Z)|^2 ,
$$
where variance denotes squared $L^2$ error. Write $c_b,S_b,L_m$ as in [the spin comparison](WILSON_KINETIC_SPIN_GROWTH.md). Then
$$
 \boxed{\displaystyle
     D\ge c_b B,\quad c_b=\tfrac12\left(\frac{2b+6}{2b+3}\right)^{1/3}
                        >\tfrac12 .}                                \tag{1}
$$
On gauge-invariant readings of a finite spatial graph of girth at least four,
$$
 \boxed{\displaystyle
         D\ge L_4(c_b,S_b)B
             =\frac{1-(1-c_b+c_b S_b)^4}{1-S_b^4}B .}               \tag{2}
$$
This includes the three-dimensional spatial tori with each period at least four. The bounds are independent of the volume. In fact the sharp ratios for unrestricted readings and for gauge-invariant readings on such graphs with an elementary square, respectively, are
$$
 \inf_{B>0}D/B=\frac12+\frac{5}{8b}+O(b^{-2}),\qquad
 \inf_{B>0,\ {\rm inv}}D/B=\frac12+\frac{7}{4b}+O(b^{-2}).           \tag{3}
$$
Here the errors are uniform in the link list or graph. We use at least one link in the unrestricted claim. In (3) the observations include the full endpoints in a common temporal gauge.

In the stationary kinetic model one may also project onto vertex gauge invariants at each transition. The lower bounds for invariant readings still hold. Gauge-averaging the endpoints independently throws away information from $X,Z$ and leaves their invariant readings unchanged, as well as that of $Y$. This realizes precisely the gauge-projected chain on those readings and observations since $K_b$ commutes with simultaneous changes of frame. The infimum after this information loss need not equal (3).

## 2. The exact diagonal form

First take a single link. Given $X,Z$, identify the quaternions with unit vectors of $\mathbb R^4$. The law of $Y$ has density proportional to
$$
       \exp\big(b\,Y\cdot(X+Z)\big),\qquad
       R=b|X+Z|,\qquad H=(X+Z)/|X+Z| .
$$
The zero sum has probability zero and can be filled arbitrarily. By orthogonal invariance $H$ is uniform on the sphere independently of $R$. The law of $Y$ given $X,Z$ is precisely a one-step kernel from $H$ at coefficient $R\le 2b$. Across links all these endpoint pairs are independent.

Use the orthogonal decomposition $f=\sum_{\bf n} f_{\bf n}$ into products of degree $n_e$ on each link, with the degree convention in [the quaternion calculation](WILSON_GLN_QUATERNIONS.md#2-the-wilson-operator). Equivalently these are the spherical harmonics on $S^3$ at each link. Convolution by the central density acts by $\lambda_{n_e}$ on the whole degree. One can see this directly from character convolution on translates of the character, since those translates span its matrix coefficients by irreducibility. Conditional on the list of radii the centers are independent Haar so the components of the conditional mean are orthogonal. With $s_n=\lambda_n(b)^2$ and $t_n=\mathbb E\lambda_n(R)^2$, this gives
$$
     D=\sum_{\bf n}\big(1-\prod_e t_{n_e}\big)\|f_{\bf n}\|^2,\qquad
     B=\sum_{\bf n}\big(1-\prod_e s_{n_e}\big)\|f_{\bf n}\|^2.        \tag{4}
$$
For $B$ use the two-step transition. Finite sums suffice first, then use $L^2$ contraction. Since $t_n\le\lambda_n(2b)^2$ by monotonicity, [the comparison (6)](WILSON_KINETIC_SPIN_GROWTH.md#3-the-gain-on-a-list-of-factors) bounds each nonconstant ratio from below by $L_m(c_b,S_b)$ for $m=\sum n_e$. The vacuum contributes zero to both forms.

The orthogonal projections onto each label list commute with vertex gauges. At a vertex with just one incident nonzero label the average there kills the whole component, since it averages a nonconstant degree in that link alone. Thus any nonempty support contributing to an invariant reading has minimum degree at least two and contains a cycle. Here the graph is simple with no loops or double edges. It follows that $m\ge4$, and $m=4$ requires precisely four distinct fundamental links. This proves (1)–(2).

## 3. Leading constants including the random radius

For completeness the expansion for the fundamental degree follows from the distribution of $x=\operatorname{Re}U$ with density proportional to $e^{bx}\sqrt{1-x^2}$. Put $y=b(1-x)$. After removing constants the density is
$$
                  e^{-y}y^{1/2}(1-y/(2b))^{1/2},\quad 0<y<2b .
$$
On $y\le b$ expand the last factor as $1-y/(4b)+O(y^2/b^2)$ and use the exponential tail on the rest. The zeroth and first moments before tilting the Gamma law of shape $3/2$ give $\mathbb E y=3/2-3/(8b)+O(b^{-2})$, using variance $3/2$. Thus
$$
           s_1=\left(1-\frac{3}{2b}+\frac{3}{8b^2}+O(b^{-3})\right)^2
                    =1-\frac3b+\frac3{b^2}+O(b^{-3}).              \tag{5}
$$
For $L=|X-Z|^2$ the two-step transition gives $\mathbb E L=2(1-s_1)=6/b+O(b^{-2})$. Also $\mathbb E L^2=O(b^{-2})$ and $\Pr(L>1)=O(e^{-c b})$ for some $c>0$ by the two one-step chords, the triangle inequality and the same one-link density. On $L\le1$, $R=b\sqrt{4-L}$, so
$$
    R^{-1}=(2b)^{-1}+L/(16b)+O(L^2/b),\qquad
    R^{-2}=(4b^2)^{-1}+O(L/b^2).
$$
Use (5) at $R$ on this event and the trivial bound one for the squared multiplier elsewhere. This yields
$$
       t_1=1-\frac{3}{2b}-\frac{3}{8b^2}+O(b^{-3}),\quad
       \frac{1-t_1}{1-s_1}=\frac12+\frac{5}{8b}+O(b^{-2}),\quad
       \frac{1-t_1^4}{1-s_1^4}=\frac12+\frac{7}{4b}+O(b^{-2}).
                                                                    \tag{6}
$$
The first ratio is attained by one real quaternion coordinate. For all other nonzero degrees $m\ge2$ the uniform bound $L_2$ already has the same two terms by [the product expansion (5)](WILSON_KINETIC_SPIN_GROWTH.md#3-the-gain-on-a-list-of-factors). In the invariant sector use the real part of the holonomy of a square to attain the second ratio. For all remaining total degrees $m\ge5$, $L_5$ has exactly this expansion. Uniformity of the lower estimate is obtained by expanding only $L_2,L_5$, not an expression whose degree grows with the volume. This proves (3).

## 4. What changes in the target theory

For the true isotropic Wilson transfer the spatial factor at the middle cut is $\exp(b\sum_{p\ {\rm spatial}}\operatorname{Re}Y_p)$. Even at a single tick this couples the middle links. The equilibrium endpoint law also changes through the Perron eigenfunction or through the two exterior intervals of a finite ring. Neither product decomposition in (4) then follows. Finally the physical test at $h$ uses $hD_{\rm mesh}$ ticks. The result here concerns the stationary kinetic chain at one tick and proves no lower bound in the isotropic continuum theory.
