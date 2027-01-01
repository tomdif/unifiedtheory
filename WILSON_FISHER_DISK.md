# A forced population of ordinary Wilson Fisher zeros

24 December 2026 AST · Proof for review · [Spectral limit](WILSON_FISHER_SPECTRUM.md) · [Rational checks](scripts/wilson_fisher_disk.py) · [Record](data/wilson_fisher_disk.json)

## 1. The obstruction

Take a fixed spatial three-torus with integer sides at least **three** and time length $n$. Use the ordinary four-dimensional $SU(2)$ Wilson partition function $Z_n$ with probability Haar, or its trace on the center-neutral space. Count zeros with multiplicity in the complex coupling $z$.

For $0<R\le4$ put $c=(R/4)^4$. For every integer $q\ge1$,
$$
 \boxed{\displaystyle
 P(R):=\lim_{n\to\infty}\frac1n
   \sum_{Z_n(a)=0,\ |a|<R}\log\frac R{|a|}
 \ \ge\
 \frac{1}{2q+3}
 \log\left(\frac{7R^2}{24}\,
      c^2\frac{\sum_{j=0}^{q-1} c^{2j}}{1+c^q}\right).}           \tag{1}
$$
The time limit here precedes any spatial limit. The lower bound is independent of the spatial size. For instance,

| $R$ | $q$ | lower bound on $P(R)$ |
|---:|---:|---:|
| 3.35 | 7 | 0.0021896 |
| 3.40 | 5 | 0.0149117 |
| 3.50 | 4 | 0.0454991 |
| 3.60 | 3 | 0.0797660 |
| 3.75 | 3 | 0.1316925 |
| 4 | 2 | 0.2200635 |

Since $\sum_{j=0}^{q-1}c^{2j}/(1+c^q)=(1-c^q)/(1-c^2)$ for $c<1$, a strictly positive result follows for every $R>R_*$ where
$$
       (R_*/4)^8(1+7R_*^2/24)=1,\qquad
       3.33817633<R_*<3.33817634 .
$$
At $R=4$ the bound in (1) is $\log(14/3)/7$ for $q=2$. Use monotonicity for larger radii. At each fixed spatial size a smaller disk about zero contains no zeros for all sufficiently large $n$ by ordinary strict dominance near zero. Thus the positive lower bound gives **at least linearly many zeros in time** in each larger disk, with a count constant that may depend on the spatial size. The limiting measure has support meeting the closed disk of radius $R_*$. The ordinary partition function is positive on the real axis.

The [earlier radius-four test](external/yang_mills/FisherZerosOfBiasedWilsonCubeSums.txt) concerned biased partition sums with different spatial sizes. Here the raw time traces themselves are tested. The result rules out certain disk continuations. It supplies no upper estimate for the negative term in the [strip gap inequality](WILSON_FISHER_SPECTRUM.md).

## 2. The transfer expansion to relative second order

We work in the **neutral** space first. Suppress the overall exponential scalar and divide out the analytic trivial-link kinetic factor only in the local computation near zero. The eigenvalue ratios are unchanged. Denote the simple leading eigenvalue by $t(z)$, $t(0)=1$, and write $N$ for the number of elementary spatial squares. There is a cluster of $N$ eigenvalues $s_i(z)$, counted with multiplicities, with
$$
       \frac{s_i(z)}{t(z)}
          = (z/4)^4\,[1-(7/24)z^2+O(|z|^3)],                     \tag{2}
$$
and all remaining eigenvalues are $O(|z|^6)$. The estimates are local at fixed spatial size. The coefficient agrees with [Münster's strong-coupling glueball expansion](https://www-library.desy.de/preparch/desy/postpr/1985/desy85-007.pdf#page=6), whose leading energy terms are $-4\log u+2u^2$ in the single-link variable $u=I_2/I_1$. We give the finite-box calculation to treat complex coupling, short sides and the whole cluster.

Let $n_e=d_e-1$ be the nonnegative electric index on a link. The odd-index edges form a mod-two cycle by the vertex center action. Its winding parities vanish in the neutral space. The sum of the indices is therefore even. For example the parity of the number of odd links in each direction is the sum of its cut parities, which are all zero. If all nonzero indices are even, the minimum total degree is at least six since the occupied graph must contain a cycle and there are no loops or parallel edges. At total degree four the odd subgraph must be a four-cycle. Its even windings force zero displacement on the cover, as each side is at least three. Thus it is a fundamental elementary square. This proves the kinetic expansion
$$
       K=\Pi+u^4 Q+K_*,\qquad K_*=O_{\rm tr}(|z|^6),\qquad
       u^4=(z/4)^4(1-z^2/6+O(z^4)).
$$
The three terms act on separate orthogonal subspaces. The factorial Bessel series gives the remainder, and $u=(z/4)(1-z^2/24+O(z^4))$ follows by division.

Write $\chi_i=\operatorname{Tr} U_i$ for the ordinary two-dimensional character of a square, $W=\tfrac12\sum_i\chi_i$ and $B=\exp(zW)$ as a multiplication operator. The $\chi_i$ are an orthonormal basis of $Q$. The transfer is similar to $KB$. For a product of at most four square characters, changing one link by $-1$ shows the mean vanishes unless every distinct face occurs an even number of times. Indeed a given face has four edges and any different square shares at most one of them on these lattices. For two different faces their products of holonomies are independent Haar variables by first integrating one unshared edge of each. The fourth moment of one $\chi_i$ equals two by the scalar and adjoint decomposition of its square. In the constant and square blocks this gives
$$
 \begin{aligned}
 B_{00}&=1+Nz^2/8+O(z^3),\\
 B_{i0}=B_{0i}&=z/2+O(z^2),\\
 B_{ij}&=\delta_{ij}+\tfrac{z^2}{8}
          \big((N+1)\delta_{ij}+2(1-\delta_{ij})\big)+O(z^3).
 \end{aligned}
$$
All entries use a real orthonormal basis in the finite blocks.

For a small eigenvalue $s$ eliminate the scalar block. On the orthogonal complement the eigenvalue equation becomes
$$
        K_\perp\big[B_{\perp\perp}
        -B_{\perp 0}(B_{00}-s)^{-1}B_{0\perp}\big]\,y=s y .
$$
Every such eigenvalue is $O(z^4)$ by this equation. The square block in brackets is $[1+(N-1)z^2/8]I+O(z^3)$, since the off-diagonal terms cancel. The two off-block entries of the bracket are $O(z)$. Divide the equation by $(z/4)^4$. In this scaling the lower block is $O(z^2)$ and its coupling from the square block is $O(z^3)$, while the upper coupling to the lower block is $O(z)$. In the cluster near one, eliminating the lower block costs $O(z^4)$ in the upper block. Outside the cluster and near zero, eliminating the invertible shifted upper block leaves eigenvalues of order $O(z^2)$ in this scaling. For the count, on a fixed small circle around one the finite Schur determinant tends uniformly to $(1-\xi)^N$ in the variable $\xi=s/(z/4)^4$. The eliminated blocks are invertible there and throughout its interior. The argument principle gives $N$ roots. No eigenvalues can remain away from zero and one in the bounded scaled region by uniform invertibility. The vacuum satisfies $t=B_{00}+O(z^4)$ in this normalization by the separated scalar perturbation. Dividing by it adds $-N z^2/8$, giving $-1/8-1/6=-7/24$ in (2). This argument needs no individually labeled analytic eigenvalues inside the cluster.

## 3. A polynomial applied to two commuting operators

Now use the entire unnormalized transfer $T$. Its value at zero is the rank-one constant projection. On the tensor product of the exterior-square space and the original space form
$$
 Y=(R/z)^4(\wedge^2 T)\otimes I,\qquad X=I\otimes T .
$$
The first operator extends holomorphically through zero by (3) of the spectral note. Consider
$$
 F=Y X\,(Y-cX^2)\sum_{j=0}^{q-1}c^j Y^j X^{2(q-1-j)} .            \tag{3}
$$
It is compact and holomorphic. Its nonzero eigenvalues are obtained by evaluating the same polynomial on pairs $y,x$ of eigenvalues in the two factors. For example approximate both compact factors in norm by finite-rank matrices. In finite dimensions triangularize separately, and use continuity of nonzero isolated eigenvalues of compact operators. The factor $YX$ makes every nonzero limiting value come from nonzero factor values. Conversely pairs of actual nonzero eigenvalues have tensor eigenvectors.

On $|z|=R$, $|x|\le\rho(T)$ and $|y|\le\rho(T)^2$. Divide the polynomial by $\rho(T)^{2q+3}$ and maximize on the distinguished boundary of the unit bidisk in the two normalized variables. There with $w=y/x^2$ of modulus one, the modulus is
$$
       \left|(w-c)\sum_{j=0}^{q-1}(cw)^j\right|
                         =|1-(cw)^q|\le1+c^q .
$$
Use continuity at $cw=1$. The zero spectral radius case follows directly from the polynomial. Thus
$$
          \log\rho(F)\le\log(1+c^q)+(2q+3)\log\rho(T)
                                 \qquad (|z|=R).                \tag{4}
$$

Near the origin take $x=t$, $y=(R/z)^4t s_i$ in (3). By (2) we have $y=c\,t^2(1-7z^2/24+O(|z|^3))$. This choice gives
$$
       \liminf_{z\to0}\frac{\rho(F(z))}{|z|^2}\ge
        c^2\frac{7}{24}\sum_{j=0}^{q-1}c^{2j}.
$$
For all other choices either $x=O(z^4)$ or $y=O(z^2)$, so the same quotient is bounded above locally. The function $\log\rho(F(z))-2\log|z|$ is subharmonic on the punctured disk and extends subharmonically by the upper limit. The sub-mean inequality and (4) prove (1) for the circular mean of $\log\rho(T)$, since $\log\rho(T(0))=0$.

## 4. Returning to the full partition function

For the full transfer the spectral radius is at least the neutral spectral radius at every complex point by the invariant decomposition, and they agree at zero. The circular mean lower bound therefore holds for the full transfer too. This step removes the need to identify the winding excitations on sides three or four.

For either space Jensen's formula identifies the circular mean with $\int\log^+(R/|z|)\,d\mu(z)$, where $\mu$ is the limiting measure in §4 of the [spectral note](WILSON_FISHER_SPECTRUM.md#4-why-the-zero-measures-converge). Its convergence proof requires no lower bound on the side lengths beyond existence of the positive transfer. There is a disk around zero with a uniform strict vacuum separation at this fixed spatial size. On a smaller closed disk $Z_n/t^n\to1$ uniformly by the spectral separation and a trace-norm bound. Thus the singularity at zero in the test function can be cut off, and the continuous weight vanishes on $|z|=R$. Local weak convergence gives exactly the limit in (1).

The rational replay brackets the radius by evaluation of the increasing polynomial and uses a positive partial sum of the $\operatorname{arctanh}$ series for each logarithm. Its additional $m=2$ controls use a second factor of $Y$ in (3), which would suffice with a mere $O(z)$ bound on the small $y$ values.

