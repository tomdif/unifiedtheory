# A finite local rank calculation in four spacetime dimensions

27 December 2026 · Proof for review · [Exact integer calculation](scripts/wilson_spacetime_chart_tests.py) · [Record](data/wilson_spacetime_chart_tests.json) · [Wilson estimate](WILSON_SPACETIME_DERIVATIVE_BUDGET.md)

## 1. Geometry

Use the four-dimensional periodic hypercubic lattice with all periods at least four, or infinite time and finite spatial periods at least four. A single vertex has eight incident links and 24 incident faces. The angular list on these faces cannot have full derivative rank on the eight links, because gauge transformations at the vertex supply three null directions, leaving at most 21. Use instead
$$
 V=\{(0,i,j,k):i,j,k\in\{0,1\},\ ij=0\}.
$$
Let $E$ be the set of all positive links having an endpoint in $V$, $F$ the set of all elementary plaquettes with a vertex in $V$ and $H$ the set of all positive links in those plaquettes. These sets have
$$
                         |E|=41,\qquad |F|=104,\qquad |H|=204 .
$$
All coordinates of vertices used lie in $\{-1,0,1,2\}$. Hence the sets embed for the indicated periods. Every plaquette using a link in $E$ is in $F$. Any chosen plaquette is in a translate of $F$ by placing the origin at its positive base.

## 2. A certificate by integers

Order a positive link by $(x,i)$ with base vector $x$ then axis $i=0,1,2,3$, and a positive face by $(x,i,j)$ with $i<j$, all lexicographically. Form the $104$ by $204$ signed incidence matrix $B$, with the four entries of row $(x,i,j)$ given by
$$
              (x,i):1,\quad (x+e_i,j):1,\quad
              (x+e_j,i):-1,\quad (x,j):-1 .
$$
Write $B_E$ for the restriction to $E$. Fill a $204$ by 3 integer matrix $X$ in row-major order, starting at $\ell=1$, by
$$
                   X_\ell=((\ell^2\bmod 97)\bmod 7)-3 .
$$
Define the $104$ by $123$ matrix
$$
              Q_{q,(e,a)}=(B_E)_{qe}\,(B X)_{qa}
$$
with link-major columns. Omit the following **zero-based** column numbers
$$
      48,49,50,60,61,62,75,76,77,87,88,89,108,109,110,119,120,121,122 .
$$
The determinant of the remaining matrix in the original order is
~~~
4997199793249085501076282702240551423555847233440325564255564464128
~~~
and is $33$ modulo $101$. It suffices to verify the latter. The [script](scripts/wilson_spacetime_chart_tests.py) constructs the sets from the vertices, computes the determinant by fraction-free elimination with exact division checks, and independently chooses the pivot columns by forward elimination modulo 101 on the rectangular matrix. The modular calculation gives exactly the retained columns. The [record](data/wilson_spacetime_chart_tests.json) also includes floating-point orientation diagnostics on the original group.

## 3. Recovering the original group determinant

Put $W_q=\operatorname{Re}U_q$. Write $A(U)$ for the selected $104$ by $104$ matrix of derivatives of the functions $1-W_q$ in the three left quaternion directions at each of the links of $E$. In particular these directions act at the initial endpoint of the positive link, also when the plaquette traverses the inverse. At $U_i=q(s X_i)$, using $q(v)=(1-|v|^2/4,v)/(1+|v|^2/4)$, the expansion of $A$ is
$$
                  A(U)=s Q_{\rm sel}+O(s^2) .                         \tag{1}
$$
For an entry of the row cyclically move the inserted infinitesimal imaginary unit to the start of the face word. At an inverse traversal use the minus sign and the corresponding cyclic start after the inverse. The derivative of the price then takes the signed imaginary component of that based holonomy. Every cyclic start has first imaginary coefficient $(B X)_q$, proving (1). The derivative of the price at the exactly flat point itself is zero.

Starting instead from arbitrary links $U$ on $H$, change all of them by $U_i(z)=q(z_i)U_i$. Write
$$
      D(z)=\prod_{p\in F}\prod_{i\in p}(1+|z_i|^2/4),\qquad
                     N_U(z)=D(z)\det A(U(z)).
$$
In taking $A$ one differentiates at the new field in the standard frames. Clearing denominators row by row shows $N_U$ is a real polynomial of degree at most $8|F|=832$ in $612$ variables. Its coefficients depend continuously on $U$. The following two lower bounds are useful.

* The Euclidean coefficient norm is at least $c>0$ for **every** $U$. Otherwise by compactness some $N_U$ vanishes identically. But the independent Cayley maps from this point cover a dense product, so $\det A$ would vanish everywhere, contradicting (1).
* If the links on $H$ are sufficiently close to identity, the coefficient norm of the homogeneous part of degree 104 is at least $c'>0$. At the flat background evaluate this homogeneous part on the list $X$ above. Equation (1) gives precisely the nonzero integer determinant, since $D(0)=1$. Use continuity.

Gauge alignment is allowed for the second assertion when the whole calculation, including the column selection, is conducted in the aligned frames. At each initial sample align by a fixed site gauge, transform the perturbations by conjugating at their starting vertices, and use the fixed gauge throughout that instance of the calculation. This is an orthogonal transformation on the perturbation space. No invariance of the specified square minor under rotation of its columns is required.

## 4. Typical configurations

Use $h=(1+b)^{-1/2}$ and the Wilson law. In the full coordinate box $[-1,2]^4$ take the internal links and plaquettes, omitting any wrapping edge across the ends. Let $\mathcal G$ be the event that all those faces are within a sufficiently small fixed distance of identity. There is a gauge as in the second assertion on $\mathcal G$. To see this take the tree of ordered coordinate paths from the lowest corner. After setting its links to identity, every remaining edge is the holonomy from comparing two paths differing by moving one step past at most nine other steps. Each adjacent exchange costs at most the maximum face distance, by quaternion isometry. This proves the assertion for a small enough face threshold. By [the face Laplace estimate](WILSON_FACE_LAPLACE_ORDER.md), for $h$ small,
$$
                       \mathbb P(\mathcal G^c)\le C e^{-c/h^2} .
$$
The bound extends to all $h\le1$ with a larger constant, and to stationary time by a finite-volume limit.

Use perturbations $h z_i$ in the actual field and the scaled derivative of $t_p=h^{-2}(1-W_p)$, which is $h^{-1} A$. In the aligned frame on $\mathcal G$, and the original frame otherwise, its cleared determinant polynomial is
$$
       h^{-104}N_U(hz),\qquad
       \|\operatorname{coeff}(h^{-104}N_U(h\,\cdot))\|_2
              \ \ge\ c\,\zeta,\quad
       \zeta=\begin{cases}1&\mathcal G,\\ h^{728}&\mathcal G^c.\end{cases}  \tag{2}
$$
On the good event keep only order 104. In the other case use $832-104=728$. Thus $\zeta^{-1}$ has all polynomial moments uniformly in the sampled law. Equation (2) supplies a coefficient bound after perturbation and makes no claim of a uniform smallest singular value at each field.
