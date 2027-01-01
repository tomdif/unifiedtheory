# Integrating one spatial link or a neighboring pair

29 December 2026 (New York) · Proof for review · [Radial expansion](WILSON_RADIAL_WALK.md) · [Area theorem](WILSON_RADIAL_AREA.md) · [Verifier](scripts/wilson_radial_walk_checks.py) · [Data](data/wilson_radial_walk_checks.json)

## 1. Two uniform integral bounds

Use probability measure on $S^3$. For $\xi\in[0,6\cdot1.07]$ we have
$$
              z'(\xi)\le .47607\,z(1.12\,\xi).                       \tag{1}
$$
Here $z$ is the spherical moment generating function in [the expansion](WILSON_RADIAL_WALK.md#1-a-path-expansion-on-a-time-crossing). For $x,y\in S^3$, $0\le b\le1.07$, $|h|,|k|\le5\cdot1.07$, put $W=h\cdot x+k\cdot y$. With the nuclear norm, the sum of the singular values, we have
$$
 \left\|\int xy^{\mathsf T}e^{b x\cdot y+W}\,dx\,dy\right\|_*
       \le .368001\int e^{b x\cdot y+1.08\, W}\,dx\,dy .              \tag{2}
$$
These are unnormalized integrals. Any real bilinear insertion of absolute value at most one on pairs of unit inputs is controlled by (2) via the singular value decomposition. This also works with complex output by the triangle inequality. For one link the vector integral has length $z'(\xi)$.

Here are the finite inequality proofs. For (1) let $z_N$ retain terms through $\xi^{2N}$, $N=18$. The polynomial $.476065\,z_N(1.12\,\xi)-z_N'(\xi)$ is nonnegative by the 259 Bernstein coefficients on seven subintervals in the verifier. The derivative tail is smaller than $.000005$. Use twice the first omitted term at $\xi=6\cdot1.07$ since the ratio at index $n$ is $\xi^2/(4n(n+2))$.

## 2. Reducing the pair to polynomial matrices

Exchange $x,y$ and transpose if necessary. In a common orthonormal basis let $h=H e_0$, $k=H(p,v,0,0)$, where $0\le H\le5\cdot1.07$, $-1\le p\le1$, $0\le v\le1$. This covers zero fields as well. Take $y=Qx$ with $Q$ left multiplication by an independent Haar quaternion $(z,w,r,s)$, here using $z$ for a coordinate. Then $x\cdot y=z$, $W=H a\cdot x$ and
$$
 \begin{aligned}
 a&=(1+pz+vw,\ vz-pw,\ -pr-vs,\ -ps+vr),\\
 Qa&=(p+z,v+w,r,s),\\
 L&=|a|^2=1+p^2+v^2+2pz+2vw .
 \end{aligned}
$$
Only even powers of $W$ survive simultaneous inversion of signs. With $d_n=1/(4^n n!(n+1)!)$, the coefficients of $H^{2n}$ in the scalar integral at unit tilt and the matrix integral are respectively
$$
 P_n=d_n\mathbb E e^{bz}L^n,\qquad
 T_n=\frac{d_n}{4+2n}
    \mathbb E e^{bz}\big[Q^{\mathsf T}L^n+2n\,a(Qa)^{\mathsf T} L^{n-1}\big].  \tag{3}
$$
The second summand is zero when $n=0$. Differentiate the moment of $(a\cdot x)^{2n+2}$ twice for the second identity. The matrix is a real two by two block and a scalar repeated twice, by the remaining orthogonal symmetry. The top block of $Q^{\mathsf T}$ has rows $(z,w),(-w,z)$. The diagonal entry in the lower block of $a(Qa)^{\mathsf T}$ can be replaced under the expectation by $-pr^2$, by symmetry in $r,s$.

For $n\ge8$, $\|T_n\|_*\le P_n$ directly from the integral, and $.368(1.08)^{2n}\ge1$. In terms through $n=7$, replace $e^{bz}$ by the degree-16 Taylor polynomial. Its relative error is less than $\epsilon=10^{-11}$ since $27(1.07)^{17}/17!<\epsilon$. The scalar error at tilt $1.08$ and the matrix error in nuclear norm are each at most $\epsilon$ times the true tilted scalar partial sum. This uses nonnegativity of the even powers before integrating.

For the resulting polynomials the verifier proves the inequality with factor $.368$. It uses the exact moments
$$
 \mathbb E z^{2i}w^{2j}r^{2k}
  =\frac{(2i)!(2j)!(2k)!}{i!j!k!\,4^{i+j+k}(i+j+k+1)!}
$$
and zero for an odd power. The table uses the Bernstein basis in $b,H^2,|p|,v$, separating the two signs of $p$. For degree $D$ on $[0,u]$ the $i$-th ordinate of $x^j$ is $u^j\binom{i}{j}/\binom{D}{j}$. The respective degrees are $16,7,14,14$. At each $b$ ordinate the verifier halves the $H^2$ interval up to twice if necessary. For scalar ordinate $d$, block $\left(\begin{smallmatrix}a&b'\\c&f\end{smallmatrix}\right)$ and repeated entry $g$, it checks by integers
$$
 Y=.368d-2|g|\ge0,\qquad
 Y^2\ge\max\{(a+f)^2+(b'-c)^2,\ (a-f)^2+(b'+c)^2\}.
$$
The right side is the squared nuclear norm of the block by the determinant formula. The inequality is convex in the joint data and the Bernstein basis has nonnegative weights summing to one. All 66,600 joint ordinates pass. Restoring the error costs at most $.368(1+\epsilon)+\epsilon<.368001$ as the final coefficient. A separate eight-coordinate expansion checks 72 entries of (3) with low Taylor orders. This last test is a cross-check of the implementation.

## 3. Paying for the larger fields

Call spatial links chosen for integration marked. Require each marked link to occur exactly once in the insertion. Join two marks if they lie in a common face. Suppose the components are singletons and pairs, each pair sharing a spatial face of coupling $b$. Conditional on the other links the integrations factor across components. On a singleton the field length is at most $6B$. On a pair the other five faces on either link have field lengths in aggregate at most $5B$ per link. The common face is $b x\cdot O y$ in the exponent with $O$ orthogonal, by quaternion multiplication and inversion. Absorb $O$ by changing coordinates.

The insertion is multilinear in the marks, bounded by one on unit inputs. Apply (1) and (2) one component at a time, decomposing each matrix into unit rank-one terms with total absolute coefficient its nuclear norm. This bounds the integral by $.47607$ per singleton and $.368001$ per pair times the partition function with the following increases in coupling. On the six incident faces of each singleton use factor $1.12$, and on the ten exterior faces of each pair use $1.08$. Shared internal faces are unchanged. No face affected by these multipliers belongs to two components.

Let $m(A)$ bound every face mean for coefficients independently in $[0,A]$. Use the equal-cap bounds of [the field estimate, §2](WILSON_BESSEL_FIELD_SCORE.md#2-an-upper-bound-that-uses-the-mean-strength-of-a-field) and [the active detour argument, §§2–3](WILSON_ACTIVE_DETOURS.md#2-the-variance-that-survives-the-deletion). Only their local results enter. Their geometric test and polynomial bound are replayed here. Write
$$
    \delta_j=\frac B{1000}\sum_{\ell=1}^j m\big(B(1+\ell/1000)\big).
$$
Increase all the indicated couplings simultaneously through $1.08$, then continue only the singletons through $1.12$. The derivative of log partition with respect to the individual multiplier is the original coefficient times the face mean. Each panel uses the cap at its right endpoint and therefore bounds the whole panel. No monotonicity of correlations in other couplings is assumed.

The following $c$ satisfy both $.47607\exp(6\delta_{120})\le c$ and $.368001\exp(10\delta_{80})\le c^{3/2}$. The middle columns round the two left sides upwards.

| $B$ | Single | Pair | $c$ |
|---:|---:|---:|---:|
| 1.070 | .651122 | .517013 | .6512 |
| 1.060 | .646940 | .513390 | .6470 |
| 1.050 | .642822 | .509824 | .6430 |
| 1.040 | .638767 | .506317 | .6400 |
| 1.020 | .630848 | .499477 | .6310 |
| 1.001 | .623557 | .493190 | .6250 |

The comparison is to the partition function just before these increases, with its temporal couplings still weakened.

## 4. Which spatial links to integrate

On each chosen crossing, for every spatial undirected edge traversed exactly once, the expansion places one copy on each of the two layers. Choose one copy provisionally. For a positive edge of axis $i$ based at $x$, choose the lower or upper copy according to the sign
$$
             \varepsilon_{i,x_i}(-1)^{\sum_{j\ne i}x_j},
$$
with independent fair signs indexed by axis and plane. Use **the same signs at every crossing**. Opposite parallel edges of a spatial square choose opposite layers by even spatial periods. The signs on the incident edges of a fixed vertex are independent since each axis uses two distinct planes. No temporal face contains two marks. Within a crossing only one copy is used, and at crossings spaced by two the same edge chooses the same relative layer. Thus adjacent layers across the gap cannot both be marked on that edge. This remains true across the time seam.

All remaining conflicts are between different axes meeting at a vertex on the same layer. Count a deletion at cost one and a surviving conflict at cost $1/2$. At a vertex and layer with $k\ge2$ incidences, keep two of the same axis if possible and otherwise keep any two. This costs $k-2$ in the first case or $k-2+1/2$ in the second. For $k<2$ the cost is zero. Take the union of the proposed deletions. The actual cost is no larger than the sum of local costs because every surviving conflict was counted at its vertex. While any mark has at least two remaining neighbors, delete it. The cost cannot increase. The surviving graph now consists of singleton and pair components. If $S$ was the original number of marks and $D$ the final cost, the exponent supplied by §3 is $S-D$.

For incidence triple $q$, let $h(q)$ be half the incidence count minus the expected sum of the two local costs, splitting all incidences independently between the two layers. Direct enumeration gives the symmetric table

| $q$ up to permutation | 000 | 100 | 110 | 111 | 200 | 210 | 211 | 220 | 221 | 222 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $h(q)$ | 0 | 1/2 | 3/4 | 3/4 | 1 | 1 | 13/16 | 1 | 11/16 | 7/16 |

The incidence halves add to $S$. By averaging, some sign choice over the whole collection of paths yields $S-D\ge\sum_{t,x} h(q_{t,x})$. This proves the simultaneous factor in [the path estimate](WILSON_RADIAL_WALK.md#5-the-bound-to-sum), including vertices with an odd number of edges traversed exactly once.

