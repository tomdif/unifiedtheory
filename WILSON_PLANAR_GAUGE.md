# A planar gauge with a uniform power bound

25 December 2026 AST · Proof for review · [Use in the short-circle extension](WILSON_COLUMN_EXTENSION.md)

## 1. Statement

Let $A$ be any $SU(2)$ field on the two-dimensional square torus of side $N$, using $A_{xy}$ to transport from $y$ to $x$. Put $F_x=|1-A_{\square_x}|$ for the unit plaquette with low corner $x$. Use unit quaternion chord throughout. There is a site gauge in which
$$
          \boxed{\displaystyle
            \sum_e |1-A_e|^{7/2}
                 \le C\left(N^{-3/2}+\sum_x F_x^{7/4}\right).}        \tag{1}
$$
Count unoriented edges once. The constant is absolute. No smallness, trivialization of flat winding, or uniform distribution of the curvature is assumed. The first term allows nontrivial holonomy even for flat fields. With $\langle\cdot\rangle$ denoting a sum per site, (1) and Hölder give
$$
              \langle |1-A|^{7/2}\rangle
                 \le C(N^{-7/2}+\langle F^2\rangle^{7/8}),\qquad
              \langle |1-A|^2\rangle
                 \le C(N^{-2}+\langle F^2\rangle^{1/2}).              \tag{2}
$$
We give the discrete construction because both the power above two and the absence of any exceptional-plaquette supremum are useful in the extension.

## 2. Frame in a small-curvature box

Use sup distance and write $B(c,r)$ for a ball of lattice sites. Put $q=7/2$. Suppose $2\le r\le N/1000$ is integral and
$$
                   \sum_{x\in B(c,100r)}F_x^{3/2}\le\epsilon/r .       \tag{3}
$$
On $B(c,5r)$ there are unit quaternions $g(x)$ with
$$
                \sum_{(x,y)\text{ inside}}|g(x)-A_{xy}g(y)|^q
                                            \le C r^{2-q}.             \tag{4}
$$
Here $\epsilon>0$ is a sufficiently small absolute constant. For $r=1$, (4) holds with no condition by enlarging $C$.

For each site $u$ of $B(c,5r)$ and each $x$ in that ball take the path from $x$ to $u$ obtained by rounding the segment at equally spaced fractions $j/l$ with $l=\max(1,|x-u|_\infty)$. Use a fixed tie rule and join the successive rounded sites by changing the coordinates in order. The path stays inside their rectangle and is monotone in each axis. Append a fixed coordinate-ordered path from $u$ to $c$. Denote the transport from $c$ to $x$ along this prescription by $g_u(x)$, acting on the unit frame at $c$.

At fixed $x$, all these frames lie within chord $1/4$ of a common frame if $\epsilon$ is small enough. To see this, use an axial gauge inside a slightly enlarged box, with all horizontal links and the vertical links along one fixed column equal to one. Each remaining vertical link differs from one by at most the sum of the plaquette chords in its row, by a strip telescope. Each of the two monotone pieces crosses any row at most once. Thus the transport differs from identity in this gauge by at most twice the sum of plaquette chords in the box. This sum is at most $C\epsilon^{2/3}$ by Hölder and (3). Pairwise distances do not depend on the frame used in the argument.

For neighbors $x,y$ compare their two paths to $u$. We have
$$
     |g_u(x)-A_{xy} g_u(y)|
        \le C\sum_{p:\,{\rm dist}(p,[x,u])\le C} F_p .                 \tag{5}
$$
Here the distance uses the ordinary segment and a bounded enlargement for plaquette corners. Indeed the two subdivision counts differ by at most one. At the same index (padding a terminal point if needed) the two interpolated points have bounded distance, since changing the denominator by one shifts a point by at most a bounded number of mesh units. So do the rounded points. Join each such pair by a short coordinate path, using the given edge first and the empty path last. Between successive joins there is a loop of bounded length within bounded distance of the corresponding segment point. In the surrounding bounded square the axial estimate bounds its holonomy chord by a constant times the sum of the local plaquette chords. Multiply these comparisons along the strip, using invariance under conjugation and the triangle inequality. The number of compared steps charged to one plaquette is bounded because the segment progresses one unit in a longest coordinate at each index, except for the trivial case of coincident endpoints. This proves (5). The appended pieces cancel.

For fixed $x$ and a given plaquette $p$, at most $C r^2/(1+|x-p|_\infty)$ possible $u$ contribute to (5). At distance larger than twice the tube radius their directions lie in an angular interval of length at most $C/|x-p|_\infty$. Its sector up to radius $C r$ has area at most $C r^2/|x-p|_\infty$ and thickening by unit squares adds at most $C r$, absorbed in the bound. At smaller distances use the total count. Consequently the uniform average $\bar g(x)$ over $u$ obeys
$$
          |\bar g(x)-A_{xy}\bar g(y)|
            \le C\sum_{p\in B(c,100r)}\frac{F_p}{1+|x-p|_\infty}.
$$
All local comparisons fit in the displayed enlargement (or take the bounded $r$ cases directly by increasing $C$). The norm of $\bar g$ is at least $3/4$. Normalize at each site to get $g$. This changes the right side by at most a fixed factor. Young's convolution inequality with exponents $3/2,21/13,7/2$ bounds the $\ell^q$ norm of the right side by
$$
                C(\epsilon/r)^{2/3} r^{5/21}\le C r^{-3/7}
$$
because the kernel can be truncated at radius $C r$. Raising to $q$ proves (4).

## 3. Covering at variable radii

Small fixed $N$ are absorbed into the absolute constant. For larger $N$ let $R=\lfloor N/1000\rfloor$. At each site $x$ take the largest integer $r_x\le R$ satisfying (3) centered there, using one if there is no such radius. Success at a radius implies success at every smaller positive radius. If $|x-y|_\infty\le10r_x$, then $r_y\ge r_x/3$ because the box of radius $100\lfloor r_x/2\rfloor$ about $y$ is contained in the tested box at $x$. The bounded cases follow from $r_y\ge1$. If $r_y$ is larger, use the same argument in the reverse direction. Thus these radii are comparable.

Greedily take disjoint closed balls $B(c_i,r_i)$, $r_i=r_{c_i}$, in nonincreasing order of radii, skipping any ball intersecting an earlier chosen one. The doubled balls cover, and the balls of radius $4r_i$ have bounded overlap by comparability and packing. Moreover
$$
       \sum_i r_i^{2-q}\le C\sum_x r_x^{-q}
                   \le C\left(N^{2-q}+\sum_x F_x^{q/2}\right).        \tag{6}
$$
The first estimate uses the disjoint balls. For the second let $\mathcal M$ be the centered maximal average over square balls. Where $r_x<R$, failure at $r_x+1$ implies $r_x^{-3}\le C_\epsilon\mathcal M(F^{3/2})(x)$. Raise this to $q/3=7/6>1$. The maximal operator bound on this torus has a uniform constant. For completeness, for each site above a level choose a witnessing ball, then select disjoint balls greedily in decreasing order. Their triples cover the superlevel set and have total cardinality bounded by a constant times the selected cardinality. This gives weak type one. For a nonnegative input $f$ at level $t$ apply that bound at $t/2$ to $f\mathbf1_{f>t/2}$ and integrate with weight $(q/3)t^{q/3-1}$ to get the required strong estimate. The sites with $r_x=R$ contribute at most $C N^{2-q}$.

## 4. Gluing the frames

Put
$$
        \chi_i(x)=\min(1,(3-|x-c_i|_\infty/r_i)_+).
$$
They have bounded overlap, gradients at most $1/r_i$ and at least one weight equals one at every site. Use the frames $g_i$ from (4) on their enlarged supports. Let $\xi_i$ be independent standard real four-component Gaussian quaternions. Define
$$
         B(x)=\sum_i\chi_i(x)g_i(x)\xi_i,\qquad
                          G(x)=B(x)/|B(x)|.
$$
At each $x$ the covariance is a scalar between one and a fixed constant times identity, by the isometry of quaternion multiplication. In particular the normalization exists almost surely on the whole finite torus. On an edge the centered Gaussian $D=B(x)-A_{xy}B(y)$ has second moment
$$
         \mathbb E|D|^2
           \le C\sum_{i\ {\rm touching}}
                 \big(r_i^{-2}+|g_i(x)-A_{xy}g_i(y)|^2\big).
$$
The touching indices have a nonzero weight at either endpoint. Both endpoints then belong to their enlarged supports. For any nonzero vectors the distance of their normalizations is at most twice their distance divided by the first length. Since $q<4$, choose $p>1$ with $pq<4$ and use Hölder with exponents $p,p/(p-1)$. The inverse $pq$ moment of $|B(x)|$ is bounded and all positive moments of $D$ are bounded by the corresponding power of its root second moment. Thus
$$
         \mathbb E|G(x)-A_{xy}G(y)|^q
                  \le C(\mathbb E |D|^2)^{q/2}.
$$
Summing by bounded overlap, (4) and (6) proves (1) in expectation for the gauge $G(x)^{-1} A_{xy} G(y)$. Some deterministic choice attains the bound. This proof permits rough plaquettes and large flat cycles on the same torus.
