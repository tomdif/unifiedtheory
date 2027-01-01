# Free Wilson links at an interior vertex set

27 December 2026 (New York) · Proof for review · [Spatial square](WILSON_RELATIVE_SPIN_SQUARE.md) · [Conditional estimate](WILSON_CONDITIONAL_BOCHNER_RATE.md)

## 1. Geometry and hypotheses

Use the homogeneous four-dimensional $SU(2)$ Wilson law on a torus, $e^{-b S_4}$ against product Haar, normalized to probability. Put $B=\sqrt b$, $h=B^{-1}$, $B\le m\le B^{6/5}/3$, with all periods greater than $400m$. Use a lift and write
$$
       I=\{1,\ldots,m\}^4,\qquad
       F_i=\{x:0\le x_i\le m,\quad 1\le x_j\le m\ (j\ne i)\}.
$$
Free the links $F=\{(x,i): x\in F_i\}$ touching $I$. All other links are held fixed in each conditional measure. We still take expectations under the full Wilson law, i.e. average the conditional calculation over its actual exteriors.

Write $D_I$ for the gauge differential $D_i\theta=\theta-T_i\theta$ with $\theta$ zero off $I$, $T_i=\operatorname{Ad}_{U_i}S_i$, $S_i$ positive unit translation. Its output is supported in $F$. We require a field $f$ in the [initial vertex frames](WILSON_INTEGRATED_BOCHNER.md#1-the-operator-and-normalization), supported on $F$, satisfying
$$
                       D_I^* f=0 .
$$
Extend $f$ by zero. For the conditional variations we also require equivariance under the gauge group at $I$, with identity off $I$. There is no equivariance hypothesis at exterior vertices. A change of frames on the whole torus can still be used to evaluate any tensor at a sample. It acts on its components by isometries, with no assertion equating the field at two different exterior data.

Define relative differences for $f_i$. For $\ell\ne i$ retain the entire difference in direction $\ell$, including differences against zero. For $\ell=i$ retain only differences with base in $F_i$ and $0\le x_i\le m-1$. Let $\Pi$ denote this deletion operator on the difference array and write
$$
   q=\Pi\delta f/h,\qquad G=\Pi D f/h,\qquad
               \mathcal E=\|q\|^2+\|f\|^2,\qquad \delta_\ell=1-S_\ell .
$$
Here $D$ on a link list takes covariant differences of its components in the initial vertex frames. Evaluate $q$ in the [regular frame](WILSON_STRONG_GAUGE_LAW.md) on a surrounding cube of side $3m$, on the event $\mathscr G$ there. As in [the quantitative estimates](WILSON_QUANTITATIVE_SPIN_CONTROL.md#1-parameters), use weight $m^{-4}$ once in array and matrix squared norms and in Hessian forms. Set $A=B^{10^{-9}}$, $s=\lfloor B^{1/100}\rfloor$, $K=\lfloor s^{1/100}\rfloor$, $n=\lfloor s^{1/20000}\rfloor$.

## 2. Exact removal of the end terms

Let $H_U(f)=\operatorname{Hess} S_4(f,f)$ include every touching face with the indicated normalization. On these fields the [exact spin identity (3)](WILSON_SPIN_HESSIAN.md#3-the-second-spin-contribution) gives
$$
             H_U(f)= h^2\|G\|^2+
                 m^{-4}\sum_{x,\ i<j}\mathcal R_{ij}(x).              \tag{1}
$$
In fact the full divergence $D^* f$ is zero in $I$. At any exterior vertex incident to a free link there is precisely one such link. Its contribution to the squared divergence there is exactly the squared norm of that link field, since the transport is orthogonal. These are exactly the omitted terms of the full squared difference norm, one for each end of each $i$-line of $f_i$. Subtract this divergence penalty. Every difference in $\mathcal R_{ij}$ has distinct difference and component directions, so none has been deleted. The identity even holds without the constraint if one adds $\|D_I^* f\|^2$ on the left.

In the flat limit this gives free ends in direction $i$ for $f_i$ and zero exterior values in the other three directions. Omitting the outside divergence while retaining all four zero-extension energies would overestimate the available lower bound.

## 3. Trace and products

Write $E_r$ for the strip of sites within maximum distance $r$ of any of the coordinate planes at $0$ and $m+1$. For $1\le r\le C s$ the following bounds hold:
$$
        \|{\bf1}_{E_r}f\|\le C\sqrt{rh}\,\sqrt{\mathcal E},
       \qquad
        \|S_z f-f\|\le C |z|_1\sqrt h\,\sqrt{\mathcal E}.              \tag{2}
$$
For the first, on each nonempty line along any one direction and any site of that line inside the support interval, choose an internal segment of length $\lfloor B\rfloor$ containing the site. By averaging and telescoping, the squared value there is at most
$$
        C B^{-1}\sum_{\rm line}|f_i|^2
             +C B h^2\sum_{\rm line}|q_{\ell i}|^2 .
$$
Only internal differences occur. Sum over the $O(r)$ end sites, parallel lines, components and directions. For the second bound use the first to pay for deleted jumps in the ordinary unit differences, then telescope. There is an analogous estimate for transported translations, using $\|G\|^2+\|f\|^2$ in place of $\mathcal E$, by comparing in line frames, or applying the first estimate to $|f_i|$. Along deep interior paths of length $r$ the corresponding norm of the shift difference is at most $r h\|q\|$ or $r h\|G\|$ for a translated path shape using retained edges only.

The [tile estimates (1)–(2)](WILSON_QUANTITATIVE_SPIN_CONTROL.md#2-tile-estimates-without-a-growing-sobolev-constant) hold with $h\|q\|$ in the error terms replaced by $\sqrt h\sqrt{\mathcal E}$. Indeed the ordinary unit shifts now have the bound (2), hence the error for piecewise averages on full tiles is at most $C s\sqrt h\sqrt{\mathcal E}$ by discrete Poincaré. All other inputs to the tile estimates are unchanged. In particular for a polynomial of degree at most two with sum of absolute coefficients $a$ and range at most $K$, the cost of Gaussian replacement against $f_i(x) f_j(x)$, component by component, is at most
$$
                  C a(s^{-1/1000}+A^2\sqrt h\,s)\mathcal E .           \tag{3}
$$
Either $f$ factor can first be shifted by at most $C n$ with the same error. If it is necessary to restrict the quadratic sum to the interior distance greater than $C n$, the cost of deleting the remaining sites meeting the shifted supports is at most $C a A^2 n h\mathcal E$ by (2). These estimates only use the zero extension and hold simultaneously over all lists obeying the geometry.

