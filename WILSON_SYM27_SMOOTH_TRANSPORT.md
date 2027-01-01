# Transport of a smooth error through a group of sym27 steps

23 December 2026 · Proof for review · [Classical input](WILSON_SYM27_CLASSICAL.md) · [Linear interpolation](WILSON_SYM27_CUBIC.md) · [One loop](WILSON_SYM27_ONE_LOOP.md) · [Fixed-order recursion](WILSON_SYM27_FINITE_ORDER.md)

## 1. Why keep the quadratic response of a single density?

The error $M b^{-P}$ in a log integral is too large on exponentially large boxes for every fixed $P$. Here we consider transporting a *local function* of the fields, at fixed regularity, instead of accumulating bounds on its absolute value. The input need not have a convergent expansion in Wilson loops. No assertion of convergence of the weak-coupling series will be needed.

Use the four-dimensional cover, unit quaternions, the classical stationary actions $A_i$ and the rooted one-step interpolations $\widehat U_i$. As in the stationary calculation the cell-tree variables are fixed to identity. Each fine site belongs to one fine cell, including the sites on trees. We use the same choice of trees and the same projection of density bases by coordinatewise integer division at each step. Write $\mathcal R(d)$ for fields of maximum plaquette chord at most $d$. A density $f$ is a real gauge-invariant function based at 0. Its translates $f_x$ define the interaction by summation. We do **not** identify densities differing by a translated difference. Constants in a density are subtracted at identity.

For $j=1,\ldots,4$ put
$$
   N_j(f;\mathcal U)=
     \sum_{e_1,\ldots,e_j} e^{s \max_l |e_l|}
            \sup_{\mathcal U}|D_{e_1}\cdots D_{e_j}f|,\qquad
   N_0(f;\mathcal U)=\sup_{\mathcal U}|f|.
                                                                       \tag{1}
$$
Here $|e|$ is the maximum norm of the starting site of a positive link, derivatives are ordered derivatives by left multiplication, and we take the real multilinear operator norm. Constant factors for components will be harmless. The norm $N$ is the sum through four. Functions and their derivatives are continuous in the product topology on the indicated field sets, with derivatives taken on a slightly larger open neighborhood in the uniform metric. Equivalently one may give the uniform estimates on closed inner sets of an open domain, keeping the stated margins. In addition to derivatives in finitely many sites we use the ordinary chain rule for uniformly bounded link variations. This follows from the summable derivative bounds by finite truncations for paths with a uniform neighborhood in the domain. For instance one integrates along short increments truncated to finitely many links, passes to the limit by continuity and (1), and partitions longer paths. Polynomial growth in distance in tested tangent vectors is also allowed in summable Taylor coefficients at a point.

Set
$$
     H(f)=\sum_{e,l}e^{s\max(|e|,|l|)}|D_eD_l f(I)|.
$$
All first derivatives vanish at identity by conjugation symmetry. The bilinear form at identity is therefore symmetric and its color blocks are scalar by the same symmetry. Denote by $m(f)$ its restriction to constant infinitesimal fluxes in a common color, a real symmetric $6\times6$ matrix. More explicitly test it on link vectors $a_j(x)=\sum_{i<j} B_{ij} x_i\,\mathbf i$ and polarize in the six entries of $B$. Then $|m(f)|\le C_s H(f)$, where any fixed matrix norm can be used. An infinitesimal gradient of polynomial growth makes zero contribution in either slot by the first gauge identity differentiated at identity, first for compact support and then by truncation. This permits any gauges for these test vectors.

For $L=2^a$ let $T$ denote the composition of $a$ stationary interpolations and write $\mathcal P f(V)=\sum_{\xi\in B_L} f_\xi(T(V))$ with $B_L=\{0,\ldots,L-1\}^4$. Every estimate below is uniform in the initial depth. We will prove
$$
  m(\mathcal P f)=m(f),\qquad
  H(\mathcal P f)\le C_s |m(f)|+(C_s/L)H(f).                           \tag{2}
$$
The exponent $s>0$ can be chosen **before** taking $L$ large. The scalar symmetry of a fully summed action is not required. In particular no repeated symmetrization on the space of representatives is necessary.

The second estimate we need is contraction on the third and fourth derivatives, up to lower derivatives. In this estimate we allow small random displacements in every free link of each interpolation. We first work at fixed displacement data. In the given tree chart replace a one-step link by $\exp X_h\,\widehat U_i(V)_h$ with $|X_h|\le r$ on free links and keep tree links fixed. Write $T_X$ for the composition with these changes. All derivatives in a direct pullback hold the $X_h$ fixed. A single realization need not commute with gauges. Define $\mathcal P_X$ by using $T_X$ in $\mathcal P$.

There is an absolute $C_*>1$ in the local comparison of §2. Take $L$ sufficiently large and fixed and $d$ small enough depending on $L$, then take $r$ sufficiently small compared to $d$. For $f$ on $\mathcal R(d)$ and outputs in $\mathcal R(C_*d)$ we will show
$$
 \begin{aligned}
 N_3(\mathcal P_X f)&\le C_s L^{-2}N_3(f)+C_L H(f)+C_L(d+r) N(f),\\
 N_4(\mathcal P_X f)&\le C_s L^{-4}N_4(f)+C_L\{N_3(f)+H(f)\}
                                                    +C_L(d+r) N(f).
 \end{aligned}                                                        \tag{3}
$$
The constants $C_s$ are independent of $L$. The supremum over all the allowed displacements can be taken inside the individual derivative bounds in (1). There is room for any fixed enlargement of $C_*$ if $L$ is chosen accordingly. A third-order norm alone would not provide the second-order-in-noise estimate for the quadratic coefficients used later.

## 2. Local comparison with the flat field

We give details that are useful for smooth, nonanalytic densities. Truncate a lattice configuration to the cube of radius $R$ by clamping every site coordinate to $[-R,R]$, mapping collapsed links to 1 and other links to the indicated oriented link. Write $V^{[R]}$ for this pullback on the cover. It preserves the plaquette bound, since every face maps to a face or collapses. At $R=0$ it is flat identity, and the sequence converges in the product topology. It also respects gauge transformations by clamping the site gauges.

Consecutive truncations can be compared after a gauge transformation. At each site join its two images by a fixed ordered shortest path of length at most four in the original field. Use these transports as gauges on the larger truncation so its frames match those of the smaller. The resulting link differs from the smaller link by a holonomy of length at most ten on the cover, hence by at most $C d_0$ in chord when $V\in\mathcal R(d_0)$. This follows by sorting the steps and cancelling backtracks. The transformation is identity on the smaller cube, and all changed links have starting radius at least $R-1$ in comparing radii $R,R+1$. Join corresponding links by shortest arcs. The path stays in $\mathcal R(C_0 d_0)$ for some absolute $C_0$. This argument uses a fresh comparison at each radius. The curvature factor is never multiplied over radii.

For a gauge-invariant $f$ defined with bounds on $\mathcal R(C_0d_0)$, summing the increments gives
$$
       |f(V)-f(V^{[R]})|\le C_s d_0 e^{-sR} N_1(f).                  \tag{4}
$$
In fact the inner bound for one increment uses the sum of derivative suprema with the one slot outside the smaller cube. With other fixed slots inside the smaller cube, one has the same estimate on differentiated increments using the next derivative, since the change of gauge acts trivially on the tested links. In particular two fields agreeing in the cube have exponentially close values and lower derivatives, with a reduced exponent if the tested slots reach the inner half. Constants at small $R$ allow for conventions on the endpoints.

For a more uniform comparison choose rooted coordinate paths from 0 to every site (one coordinate at a time) and rotate each link into the frame at 0 by those paths. Write $V^\circ$ for this representative. A link starting at distance $n$ is the product round a loop of length at most $C(1+n)$, so differs from 1 by at most $C(1+n)^2d_0$. The comparison gauge above, in these rooted frames for the two truncations, differs from identity at each starting site by at most $C(1+n)^2d_0$, by the same loop estimate. It is identity in the common cube. Consequently, for $j=1,2,3$ and $0<s'<s$,
$$
 \sum_{\boldsymbol e} e^{s'\max |e_l|}
   \sup_{V\in\mathcal R(d_0)}
    |D^j_{\boldsymbol e} f(V^\circ)-D^j_{\boldsymbol e} f(I)|
 \ \le\ C_{s,s'} d_0 (N_{j+1}(f)+N_j(f)).                            \tag{5}
$$
Indeed, in addition to integration of the next derivative, rotate each of the tested frames back using the preceding estimate on the adjoint rotations. For a tuple of radius $n$ at most $n+2$ comparisons require any such rotation, at cost $C_j(1+n)^2d_0$ times the derivative bound. For differentiation along the comparison arcs any extra slot at radius $m$ is charged at most $m+2$ times. These polynomials are summable against the spare exponential. This proves (5) with the sum of suprema. The convergence of the differentiated truncations follows from product continuity. No homotopy of a whole periodic field to the trivial connection within its original sector has been used.

For $j=1,2$ the same argument gives useful bounds in **the original exponent** if the derivative bounds themselves have spare weight on the larger domain, or if the first two derivatives are estimated directly by the chain rule. In §5 we will use the latter method. We use (4) with $C_*\ge C_0$ for the output values. For inputs to (5) the bottom curvature will be at most $d/C_0$.

## 3. Profile estimates with an exponent independent of group size

There is a common positive exponent on which one-step stationary maps have summable derivatives through every fixed order in output cells, uniformly in their initial level. This follows from their word representations on a smaller fixed regular domain in the [classical proof](WILSON_SYM27_CLASSICAL.md) by marking slots. Left displacement by fixed group elements does not affect the estimates. Composing through any fixed number $a$ of steps preserves a common smaller exponent, allowing constants $C_L$. Indeed a row for the link starting at $x$ is weighted in the distance from $\lfloor x/2\rfloor$ in its output. In a composite use maximum distance over the differentiated slots. The distance paid by the immediately following layer includes the full distance of its slots from its assigned base, while earlier-layer distances are divided by at least two, up to fixed rounding. Products on the branches can be summed by using a weight for each branch separately. The argument iterates, including one further directional derivative in the displacement data with a uniform sup bound there. Hence no reduction of the exponent depending on $a$ is needed. In particular a direct pullback of a density through $L$ costs at most $C_L N(f)$ in (1), even with the sum over offsets. For a term involving an input tuple of radius $n$, the weight required of that tuple is at most $e^{s n/L}$ times an absolute rounding factor. These assertions also apply to the first two derivatives on the larger output domain.

Let $W_x$ be the linear map on coarse link tangents producing all six fine curls at fine site $x$ at identity. For a row operator on coarse links use $|\cdot|_s$ for the sum of its entry norms times $e^{s|e|}$. At any common sufficiently small $s>0$,
$$
 \begin{aligned}
 \left\|\,|W_\xi|_s\,\right\|_{\ell^2_\xi}&\le C,
 &\left\|\,|W_\xi|_s\,\right\|_{\ell^4_\xi}&\le C/L,\\
 \left\|\,|W_{\xi+\hat\mu}-W_\xi|_s\,\right\|_{\ell^2_\xi}&\le C/L .
 \end{aligned}                                                        \tag{6}
$$
Here the shift is on the full lattice, including translation to the next output cell at a wrap. The first two assertions follow directly from [the curvature interpolation (3)](WILSON_SYM27_CUBIC.md#2-interpolation-of-curvatures). For the last use [the full difference (10)](WILSON_SYM27_ONE_LOOP.md#5-the-quadratic-transport-loses-two-powers-of-length) and shift the Fourier contours to estimate the cell $\ell^2$ norm of each Fourier coefficient, then sum with a smaller weight. Under any fixed integer shift $u$ of all $\xi$, all right sides are multiplied by at most $C e^{s |u|/L}$, since reduction to cell offsets is a permutation. For a difference by $u$, telescoping adds at most $4|u|$ times this bound.

The zero-displacement interpolation sends maximum chord $d'$ to at most
$$
                            C d'/L+C_L(d')^2.                         \tag{7}
$$
For clarity, the linear term in this bound can be obtained without carrying an $L$-dependent exponent. Use the degree-one expansion of [the classical proof (7)](WILSON_SYM27_CLASSICAL.md#42-the-profile-of-the-fine-curvature) or apply the same linear path replacement to the composition. In the latter case, for each fixed $L$ the rooted shifts relative to the pullback have word expansions on some positive radii by the finite compositions. Their constants are uniform in the initial level. The fine face has no constant imaginary term. The one-insertion coefficient after shortest-route replacement is an exponentially local kernel $P'_\xi$ on the six face components. Its product with the curl is $W_\xi$. Replace it by the controlled kernel $P_\xi$ of the curvature interpolation. The difference annihilates curls and costs $O_L((d')^2)$ by the covariant cube identity and the exterior division in [§4.1 of the classical proof](WILSON_SYM27_CLASSICAL.md#41-covariant-exterior-differences). The real part uses the branch at 1. This gives (7). Intermediate fields have chord $\le C_L d'$, and the displacement inputs add at most $C_L r$ by the derivative bounds. Choose $L$ with $C C_*/L$ smaller than $1/(4C_0)$, then choose $d,r$ so the entire bottom is well within $d/C_0$ for every allowed output. All intermediate fields remain within the common stationary domains.

At a nonflat regular output and fixed $X$, let $w_\xi$ be the row norm of the derivative of the **full group-valued fine plaquette** with respect to output links, taking the supremum inside the sum. Then
$$
                    w_\xi\le C|W_\xi|_s+C_L(d+r).                    \tag{8}
$$
To see this, changing the small displacements to zero first costs $C_L r$ by the derivative bounds. At zero displacement gauge covariance permits rotating the output into a rooted frame at 0 for this estimate. The chain of stationary solutions transforms by the gauge on the final cell roots extended constantly to their finer cells, and norms of the slot rotations are one. In this rooted frame each coarse link at distance $n$ differs from identity by at most $C(1+n)^2 C_*d$. The common differentiated tails give the $C_L d$ estimate. More explicitly apply the truncation comparisons of §2 to the derivatives of the covariant plaquette, including the rotation of its one output frame. The compared regular outputs can be allowed the further fixed factor $C_0$ in this argument, by shrinking $d$ in the stationary domains. The roots for $\xi\in B_L$ project to 0. Use a spare exponent in the composed stationary derivative bounds to sum the polynomials in (5). At identity the derivative of the plaquette has imaginary part $W_\xi$ and zero real part. This proves (8) using only the common exponent for derivative estimates. In (7) the expansion on possibly smaller radii served only for a bound on values.

For each $\xi$ put the bottom field in rooted coordinates around $\xi$. A fine link $u$ relative to that base becomes a product around a loop of length $O(1+n)$, $n=|u|$. Denote the derivative row of this rooted link by $R_{\xi,u}$. Sorting the loop gives a product of $O((1+n)^2)$ conjugated plaquettes with connectors of length bounded by a fixed polynomial in $1+n$. Each displacement of a connector position from $\xi$ can be taken at most $C(1+n)$; in fact one may sort the original coordinate paths within their enclosing box. When differentiating a conjugation, the derivative on the connector or its inverse is multiplied by the plaquette minus 1 after combining the two terms. Its cost thus includes $C_L(d+r)$. All undifferentiated unit transports have norm one. It follows from (6)–(8) that with some fixed polynomial $p$ and absolute $c$,
$$
 \begin{aligned}
  \left\|\,|R_{\xi,u}|_s\,\right\|_{\ell^2_\xi}
       &\le p(1+n)e^{cs n/L}\big(C+C_L(d+r)\big),\\
  \left\|\,|R_{\xi,u}|_s\,\right\|_{\ell^4_\xi}
       &\le p(1+n)e^{cs n/L}\big(C/L+C_L(d+r)\big).                    \tag{9}
 \end{aligned}
$$
These inequalities allow absolute suprema in each entry as in (8). For higher derivatives of one rooted link use the coarser $C_L p(1+n)e^{cs n/L}$ entry-sum bound directly from the paths. Increase $p,c$ once for the finite number of orders.

## 4. The quadratic response

For an oriented rooted link $u$ let $a_u$ be the row of six signed areas of the loop just described. Then the derivative of that rooted link at a constant infinitesimal flux $B$ on the fine lattice is $a_u B$. Write $h_{uv}$ for the scalar color blocks of $D^2 f(I)$. We have
$$
                     m(f)=\sum_{u,v}a_u^t h_{uv} a_v.                 \tag{10}
$$
This is the gauge-fixed version of the definition in §1. At identity and zero displacement let $R^0_{\xi,u}$ be the rooted derivative row, identified with an imaginary tangent. It is the signed sum of the corresponding rows of $W$ on the plaquette filling. Therefore
$$
 \left\|\,|R^0_{\xi,u}-a_u W_\xi|_s\,\right\|_{\ell^2_\xi}
                   \le C L^{-1}p(1+n)e^{cs n/L}.                      \tag{11}
$$
Use (6) along the shifts from $\xi$ to those faces. Each is of length at most $C(1+n)$. Now
$$
       D^2(\mathcal P f)(I)=
         \sum_{\xi,u,v}(R^0_{\xi,u})^t h_{uv} R^0_{\xi,v}.
$$
There is no term with a first derivative of $f$. Replacing each of the two rows by the common $W_\xi$ with its area factor costs $C_s H(f)/L$ by (9), (11) and Cauchy–Schwarz in $\xi$. Indeed $p(1+n)^2 e^{2cs n/L}$ is paid by $C_s e^{s n}$ when $L$ is large, using $n=\max(|u|,|v|)$ for the pair. The remaining sum is $\sum_\xi W_\xi^t m(f) W_\xi$, bounded by $C|m(f)|$ by (6). This proves the inequality of (2).

At infinitesimal constant flux in a single plane the fine interpolated curvature is the same constant divided by $L^2$ by [the constant background argument](WILSON_SYM27_BETA.md#2-stationary-background-and-hessians). By linearity this holds in all six planes simultaneously at first order. Equivalently test the exponentially summable $W$ on the linearly growing potential. Each translated density gives the same response $m(f)/L^4$, since the fine vector potentials at different anchors differ up to translation by gradients. Summation over $L^4$ offsets gives the equality of (2). Only the linear interpolation is used here.

## 5. Higher derivatives and the finite-component recursion

Gauge invariance of the **density** permits evaluation on the bottom rooted links separately at each translated base, even though the fixed-displacement interpolation itself need not be gauge equivariant. Differentiate this expression by the chain rule in left frames. The terms of highest input derivative in order $j$ have exactly $j$ first derivatives of rooted links. All other terms involve fewer slots and higher link derivatives, including derivatives of the changes of frame. The latter have the same coarse polynomial bounds as for higher rooted derivatives. For example the matrix differential of a rooted link is right multiplied by the inverse rooted link to give the left multiplication generator. Differentiating this factor uses one more ordinary link derivative.

For $j=3$ sum the product of the three first derivatives over $\xi$ using the cell norms $2,4,4$ of (9). For $j=4$ use $4,4,4,4$. This costs respectively $C_s L^{-2}$ and $C_s L^{-4}$, plus $C_L(d+r)$ times the respective input derivative norm. In fact the product of the fixed polynomials and four exponentials of (9) is bounded by $C_s e^{s n}$ when $L$ is large. For the terms using one or two slots estimate the first derivative of $f$ and its second derivative minus the identity Hessian by (5) with $s'=s/2$. This absorbs the fixed polynomials and $e^{4cs n/L}$ for large enough $L$, since the bottom chord is $O_L(d+r)$ with the required margin. The other derivatives of the maps have constants depending only on $L$. This proves (3). Exactly the same argument, or the direct first and second chain rules, gives
$$
  N_1(\mathcal P_X f)+N_2(\mathcal P_X f)
       \le C_L H(f)+C_L(d+r)N(f).                                      \tag{12}
$$
If $f(I)=0$ the corresponding $N_0$ bound follows from (4) on the bottom. All estimates here concern direct derivatives, and allow probability averages *after* differentiation.

We specify the numerical recursion to be used with these estimates. Suppose a group of steps has a gauge-invariant output $f_+$, normalized at identity, whose derivatives of orders 1 to 4 are the expectations of the direct derivatives above with errors in (1) at most
$$
               C_L\left(b^{-1/2}N(f)+b^C N(f)^2+b^{-P}\right).        \tag{13}
$$
Assume its Hessian at identity differs from the zero-displacement deterministic Hessian in the $H$ norm by at most
$$
               C_L\left(b^{-1}N(f)+b^C N(f)^2+b^{-P}\right).          \tag{14}
$$
The direct distributions may depend on $V$. For the value one can use (4) on the output, with derivative bounds on the larger output set, or the bound on the bottom value plus normalization and the same error as (13). The estimates use an input domain $\mathcal R(d)$ and reproduce the norm there. They allow the larger output domain in (3) and (12), with the input still on $\mathcal R(d)$. Intermediate norms for a fixed finite group can have any uniform $C_L$ bounds.

Take $P>C+3$ and work as long as $N(f)\le b^{-C-1}$. Thus $b^C N(f)^2\le b^{-1}N(f)$. There is an equivalent norm $Z$ including $H,N_0,\ldots,N_4$ with positive fixed weights for which
$$
 \begin{aligned}
 Z(f_+)&\le \tfrac12 Z(f)+C' |m(f)|+C' b^{-P},\\
 |m(f_+)-m(f)|&\le C' b^{-1} Z(f)+C' b^{-P}.                          \tag{15}
 \end{aligned}
$$
For the first inequality choose $L$ so that the diagonal factors in (2) and (3) are below $1/8$. In the order $H,N_3,N_4,N_1,N_2,N_0$ the remaining fixed linear terms are strictly below the diagonal. Give each successive component a sufficiently small positive weight. These terms then cost at most another $1/8$ of the norm. With $L$ and the weights fixed take $d,r$ small so that their errors cost at most $1/8$, then take $b$ large. The second inequality follows from (2), (14) and the bound of the flux functional by $C_s H$. The constant $C'$ is independent of the number of groups.

For clarity, in using this ordering the linear coefficients of (2), (3), (12) are determined before shrinking $d,r$. A constant from the error terms (13)–(14) can depend arbitrarily on the final choices of these radii. The exponent $s$ must be common to the profile estimates and the response estimates. It may be very small, but it must be decided before $L$. If the available exponent depends on $P$, choose $P$ first using a bound for the power $C$ in (13)–(14) independent of $P$.

Starting with zero error, if the running parameters are comparable to an initial $B$ for at most $C''B$ steps, (15) gives $Z=O(B^{1-P})$ uniformly. Indeed the quantity $|m|+K Z/B$ with $K$ sufficiently large has one-step factor at most $1+C'''/B$ and source at most $C''' B^{-P}$. Sum that inequality and then the first inequality of (15). This closes the assumed smallness for sufficiently large $B$. The argument allows all six-by-six quadratic entries to drift, with no scalar projection into the running coupling.

This last conclusion needs the analytic response estimates (13) and (14). In particular a bound $O(b^{-1/2})$ in place of $O(b^{-1})$ in (14) would allow a growing factor exponential in $\sqrt B$. The point of the fourth derivative and of keeping the density at its own anchor is to avoid this loss.

