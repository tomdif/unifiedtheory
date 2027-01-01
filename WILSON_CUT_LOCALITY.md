# Information carried by a Wilson cut through a local box

[Refined chart](WILSON_REFINED_CHART.md) · [Harmonic boundary data](WILSON_HARMONIC_TAIL.md) · [Opposite cuts](WILSON_AVERAGE_CUT.md)

A three-dimensional patch can occupy almost the entire central slice of its four-dimensional box. The information it shares with the box exterior admits an upper bound of order **area times squared log side**. If the patch stays a fixed fraction of the side away from the walls, the bound becomes **polylogarithmic**. Conditioning on a finite description of the exterior harmonic field gives a smaller error that can be summed over many patches. The estimates apply to the raw links with their gauge freedom intact.

## 1. Statements

Use the ordinary isotropic periodic $SU(2)$ Wilson law on a four-dimensional rectangle, all periods at least $b$, plaquette price $b(1-\operatorname{Re}U_f)$ in unit quaternions. Take an even box side $L$ sufficiently large, with
$$
 L^{10}/b\le\varepsilon^2,\qquad b\le L^{20},\qquad
 \lambda=L^5/\sqrt b .
$$
Here $\varepsilon$ is a sufficiently small absolute constant. In $[0,L]^4$ take all spatial links with both endpoints in
$$
           [a,L-a]^3\times\{L/2\},\qquad 1\le a\le L/4 .
$$
Write $X$ for this record and $F$ for all links outside the box interior, including its boundary $W$. An interior edge has a strictly interior endpoint. With $m=\lceil C_1\log L\rceil$ for a fixed sufficiently large constant, define
$$
 N(a)=m^4\left(\frac{L}{\max(a,m)}\right)^2,\qquad
 e_L=\begin{cases}
       (\lambda\log L)^2+L^{-12},& \lambda\log L\le1,\\
       \log L,&\lambda\log L>1 .
     \end{cases}
$$
There is a finite record $J=J(W)$ satisfying
$$
 \boxed{\quad \log|\operatorname{range}J|\le C N(a),\qquad
     I(X;F\mid J)\le C e_L,\qquad I(X;F)\le C N(a).\quad}           \tag{1}
$$
All informations are in nats. In particular $N(1)=L^2 m^2$ for large $L$. The code uses the box boundary, which can contain links at other times. It need not be computable from the cut.

For boxes with disjoint interiors, each boundary outside every other interior and no face meeting two interiors, one may sum the right hand sides of (1), using the joint codes and the exterior of all boxes. The receiver can include the entire opposite cut. For example, at $L\asymp b^{1/12}$ the conditional information for $k=o(L^2/\log^2 L)$ such patches goes to zero. This allows $k$ patches each containing order $L^3$ links. More precisely the conditioning must include the joint codes, and can additionally include any exterior data.

For one full spatial cut $A$ of volume $V$ and the opposite cut $B$ on an even time circle, taking $L\asymp b^{1/10}$ gives
$$
 \boxed{\qquad
   -2\log\|M_{AB}\|_4\le I(A;B)\le C V\,b^{-1/10}\log^2 b .
       \qquad}                                                    \tag{2}
$$
Here $M$ has kernel the pointwise square root of the joint density and the norm is Schatten. The information estimate also allows a receiver formed from links strictly outside the boxes in §6, excluding links of the cut itself. This is an estimate per spatial site. It grows with the number of sites and does not provide the bounded physical-size costs in the [average-cut criterion](WILSON_AVERAGE_CUT.md). Its main use is the local, conditional control (1). Other short-time bounds on the normalized trace can give stronger extensive pressure estimates under their own hypotheses.

## 2. Tree for a large cut patch

Use the [refined chart §§2–5](WILSON_REFINED_CHART.md#2-fixed-coordinates-and-the-two-forest-estimates), retaining the boundary tree but changing the interior forest. Use the descending vertical forest except at the vertices of the patch. On the patch take the spatial coordinate tree from its lower corner, in order $1,2,3$. Descend vertically from that corner. All paths remain monotone, so the [tree estimates (2)](WILSON_HARMONIC_TAIL.md#2-a-tree-estimate-with-a-square-root-loss) hold without a change of scale. The chart has
$$
 x=x_*+Yz,\qquad dx=r+z,\qquad z\in\mathcal D,\qquad r\perp\mathcal D .
$$
Here $x$ denotes scaled link logs, $\mathcal D$ is the image under additive curl $d$ of zero-boundary edge fields with three colors, and $Y$ gives their tree-zero primitive. The Gaussian $\gamma$ is standard on $\mathcal D$. The dimension, affine Jacobian and conditional free Haar gauges at strictly interior vertices are unchanged by the forest choice. In particular the [linear Dirichlet normalization](WILSON_HARMONIC_TAIL.md#3-the-uniform-chart-and-the-conditional-integral) is unchanged. Alternatively, changing between two forest sections adds a gradient determined by path sums. Both the coordinate change and its inverse have integer matrices so the absolute determinant is one.

The required bounds are
$$
    \|\operatorname{row}_eY\|\le C\sqrt L,\qquad
    \|Y\|_{\rm HS}\le CL^{5/2},\qquad \|Y\|_{\rm op}\le CL^2 .     \tag{3}
$$
The first two follow from the tree estimate. For the last, the vertical rows off the tree number $O(L^3)$, including the top strip and the links entering the patch from below. Horizontal rows with an endpoint on the spatial boundary, or with one spatial endpoint in the projection of the patch and the other outside it, also number $O(L^3)$. The row bound gives operator norm $O(L^2)$ on their union. All remaining horizontal entries are sums of vertical face entries from the bottom, or from the patch for columns at and above it, plus the corresponding horizontal entry at the starting height. The vertical strip sums cost at most $CL$ in operator norm by telescoping. The bottom entries are zero. Each patch entry is a signed sum of at most $CL$ distinct patch faces by interchanging the target step with later coordinates in the ordered tree path. Each used face contains the direction of that step at its fixed lower coordinate. Thus each face occurs in at most $CL^2$ patch rows and, counting the replication through heights, at most $CL^3$ rows. The row and column absolute sums bound the operator norm by $C\sqrt{L\,L^3}$. This proves (3).

## 3. Boundary events and the normalized chart cost

Here are the precise inputs from the [refined estimates](WILSON_REFINED_CHART.md). Its §3 formulas (5)–(11) and §4 formulas (13)–(16) use only the monotone tree bound and row estimate for $Y$ in the probability estimates. They apply to this forest and to the vertical forest in the concentric $4L$ box. For the larger box take $4^5\varepsilon$ small enough for that proof. To check the rectangle extension, in its pressure packing use $V_4=\prod n_i$, $N=\prod\lfloor n_i/\ell\rfloor$ for periods $n_i$, and $\ell\asymp b^{1/10}$ as chosen there. Then $V_4-N\ell^4\le4V_4\ell/b$, and the [shared-wall count](WILSON_MEAN_DIRECT.md#6-a-separate-refinement-from-the-shared-walls) still gives $4N$ disjoint wall pieces and an $O(V_4/\ell^2)$ count error. The [marked-cell inequality](WILSON_HARMONIC_TAIL.md#5-marking-and-cancellation) uses the actual length of each axis in Schatten Hölder, giving the same marked fraction. The remaining estimates are on embedded boxes.

Except on boundary data of probability at most $e^{-cL^2}$ one has
$$
            \|r\|\le CL^{3/2},\qquad \|x_*\|_\infty\le CL^{3/2}.    \tag{4}
$$
Call these boundaries regular, including the good-boundary requirements of the refined chart (11). For clarity, only the sup part of [its §5](WILSON_REFINED_CHART.md#5-the-smaller-tree-in-the-larger-cube) is needed. Every closed smaller tree word has length $O(L)$ and lies in the central half of the larger box. The larger deterministic circulation is $O(L^{3/2})$ by at most $CL^2$ swaps against an $O(L^{-1/2})$ harmonic curl. The Gaussian circulation row has norm at most $C\sqrt L$ by restricting to the smaller box and regauging on its monotone tree. The first line of the refined (16) therefore controls all the random circulations by $CL^{3/2}$ except with probability $e^{-cL^2}$. Larger scaled logs are $O(L^2)$ there, giving a scaled product remainder $O(L^6/\sqrt b)=O(L)$. The smaller tree logs satisfy the sup estimate, and subtracting $Yz$ by the same row estimate on the smaller good boundary gives (4). This argument only uses the marginal failure probabilities of the two boxes.

At regular $W$ retain the chart ball $\mathcal B=\{\|z\|\le KL^2\}$, with fixed sufficiently large $K$ as in the refined (9). Its omitted conditional mass is at most $e^{-cL^4}$. Denote the normalized retained density against $\gamma$ by $p_W$. We claim
$$
                          D(p_W\gamma\|\gamma)\le C e_L .         \tag{5}
$$
On the ball write $\sqrt b(U_f-1)_f=dx+R(x)$ and write $J_{\rm H}$ for the log Haar factor after removing the constant volume. Before normalization the log tilt is
$$
 G=-\langle z+r,R(x)\rangle-\|R(x)\|^2/2+J_{\rm H}.
$$
For $A_*=D_zR(x_*+Yz)|_0$, $R_*=R(x_*)$ and $u=L^{-1/2}\|Yz\|_\infty$, (3), (4) and the facewise second derivative bound $C/\sqrt b$ give
$$
 \begin{aligned}
 \|R_*\|&\le C\lambda,&
 \|A_*\|_{\rm HS}&\le C\lambda/L,&
 \|A_*\|_{\rm op}&\le C\lambda/L^{3/2},\\
 \|R(x)-R_*-A_*z\|&\le C\lambda u^2/L^2,&
 \|R(x)\|&\le C\lambda(1+u^2/L^2).
 \end{aligned}
$$
In the operator bound use bounded face incidence before composition with $Y$. The Haar term is bounded by $CL^4(L^3+Lu^2)/b$. Consequently, with $\Pi$ the projection onto $\mathcal D$, $v_*=-\Pi R_*-A_*^*r$ and $H$ the symmetric part of $\Pi A_*$ on that space,
$$
 \left|G-G(0)-\langle v_*,z\rangle+\langle z,Hz\rangle\right|
            \le C\lambda^2+C_K\lambda u^2,\qquad \|v_*\|\le C\lambda .
$$
Use $u\le CKL^2$ for the squared remainder. The coefficient of $u^2$ can be chosen independently of (4)'s constants using $\|r\|\le L^2$ for large $L$ and splitting the fourth power of the sum into separate fourth powers.

Put $g=G-G(0)+\operatorname{Tr}H$. The centered quadratic under $\gamma$ has fixed-order moments $O_p(\lambda/L)$ in $L^p$ norm. Indeed after division by $\lambda/L$ its eigenvalues have bounded squared sum, and for small fixed positive and negative $t$ the log moment generating function is bounded by summing $-t\sigma-\tfrac12\log(1-2t\sigma)\le Ct^2\sigma^2$ over those eigenvalues. The row estimate gives $\mathbb E_\gamma e^{c u^2}\le CL^4$, hence $\|u^2\|_p\le C_p\log L$. Hölder, the linear Gaussian moment, and Jensen for fractional powers of $e^{c u^2}$ give
$$
 \|\mathbf1_{\mathcal B}g\|_4\le C\lambda\log L,\qquad
 \int_{\mathcal B}e^{4|g|}\,d\gamma\le C e^{C\lambda\log L}
$$
after reducing $\varepsilon$. By Cauchy–Schwarz the normalizer of $\mathbf1_{\mathcal B}e^g$ is at least $c e^{-C\lambda\log L}$. Thus $\log\int p_W^2\,d\gamma\le C\log L$. If $\lambda\log L\le1$, the inequality $|e^g-1|\le |g|(1+e^g)$ gives $\|p_W-1\|_2\le C\lambda\log L+C e^{-cL^4}$, also using the Gaussian ball tail. Jensen bounds relative entropy by the log second moment in either case, proving (5).

## 4. Describing the harmonic shift on the cut

The spatial face components of $r$, indexed by their lower vertices, are harmonic in the interior by [the curl equations](WILSON_HARMONIC_TAIL.md#6-harmonicity-and-a-localized-gaussian-translation). We show that on patch faces their restrictions admit a sup norm net of radius $L^{-10}$ and log cardinality at most $C N(a)$ on the regular set. Representatives can be taken from that set.

Group the lower vertices by dyadic distance $d$ to the spatial walls, between $d$ and $2d$. For $d\ge C_2m$, split the slice into grid cubes of side $\lfloor\eta d\rfloor$ and retain those meeting this shell, with small fixed $\eta>0$. There are at most $C(L/d)^2$ such cubes by the volume of the thickened shell. From an anchor at the lower corner of each cube, approximate each scalar component by a polynomial in the three spatial offsets of total degree below $m$. Here are details of the uniform approximation.

For any ordered product of $m$ forward spatial differences, the sup norm in this cube is at most $(C m/d)^m\|r\|$. Apply the [cutoff gradient estimate](WILSON_HARMONIC_TAIL.md#6-harmonicity-and-a-localized-gaussian-translation) on $m$ nested four-dimensional boxes with successive margins comparable to $d/m$ inside a surrounding box of radius $d/3$. Reserve two layers per step for the translated harmonic equations by choosing $C_2$ large. Each difference costs at most $Cm/d$ in counting $\ell^2$, and at the end point evaluation costs at most one. Expand a path of $p\le3\eta d$ unit shifts as factors $1+D_i$, stopping each branch on reaching $m$ differences. The retained coefficients are products of binomials in the offsets since the differences commute. The remainder has at most $\binom p m$ terms of order $m$ evaluated at translated points inside the same grid cube. Its size is at most $(C'\eta)^m\|r\|$. Choose $\eta$ and then $C_1$ so this is at most $L^{-12}$ by (4).

For distances below $C_2 m$ use exact coordinates, numbering at most $CL^2m$ when present. The sum of the dimensions of the resulting piecewise polynomial spaces and exact coordinates is at most
$$
             C m^3\left(L/\max(a,m)\right)^2 .
$$
This follows by the geometric sum over shells meeting the patch, absorbing the exact coordinates when $a\le C_2m$. The approximants have sup norm at most $CL^{3/2}$. A radius $L^{-11}$ net in this finite-dimensional sup norm ball costs at most $C\log L$ per dimension in log cardinality, by packing disjoint half-radius balls. For every occupied cell choose an actual regular representative, allowing twice the approximation and net errors. Ties can be resolved by the first covering index. This proves the claimed net. Give irregular boundaries a separate symbol.

In the patch tree frame each spatial entry of $x_*$ is a signed sum of at most $CL$ spatial curls on the patch itself. Let $x_j$ denote the deterministic patch entries of the representative of code $j$. For a regular $W$ of that code, extend the difference $x_*|_{\rm patch}-x_j$ by zero to the entire edge array, obtaining $u_0$. This vanishes on the whole tree and the boundary. Thus $v=d u_0\in\mathcal D$ has
$$
              Yv=u_0,\qquad \|v\|\le C L^{3/2} L\,L^{-10}.
$$
No estimate on the absolute Gaussian translation of the representative is needed.

## 5. Conditional information and exceptions

For each regular code use as reference output the law of the patch links obtained from scaled logs $x_j+(YZ)|_{\rm patch}$ for $Z\sim\gamma$, followed by independent Haar vertex gauges. This same kernel applied to $z+v$ gives the normalized retained actual output. Indeed the forest change of variables restores independent Haar gauges on the interior vertices, and the chart event depends only on the gauge-fixed field. The relative entropy of the translated input against $\gamma$ is
$$
 D(p_W\gamma\|\gamma)+\langle v,\mathbb E_{p_W\gamma}z\rangle
                                  +\|v\|^2/2\le C e_L .
$$
The mean has norm at most $\sqrt{2D(p_W\gamma\|\gamma)}$ by testing linear Gaussian exponentials in Jensen's inequality. Data processing gives the same bound for the output.

Mix each reference with weight $\delta=e^{-L}$ of product Haar, using pure Haar for the exceptional symbol. The retained estimate increases by at most $-\log(1-\delta)$. At every exterior assignment the untruncated raw patch density against product Haar is at most $\exp(C b L^3)$, since only $O(L^3)$ bounded plaquette prices touch the patch. This follows even conditional on every other link, then by averaging. A discarded component of conditional mass $p$ has normalized density at most $\exp(CbL^3)/p$. By convexity its contribution to the divergence against the mixed reference is at most
$$
                      p(CbL^3+L)+p\log(1/p).
$$
Take $p=1$ on irregular boundaries. By §3, $\mathbb E p\le e^{-cL^2}$. Concavity and $b\le L^{20}$ make the total expected exception cost exponentially small. This handles the actual conditional laws without assuming regularity simultaneously in all boxes.

The expected divergence from the code-dependent reference dominates $I(X;F\mid J)$ by the relative entropy chain rule. Adding the entropy of $J$ gives (1). For multiple boxes as in §1 no plaquette touches two interiors. Conditional on their common exterior the kernels therefore factor, so divergences against the product of the mixed references add. No independence of the boundary codes is needed. Additional conditioning on exterior data together with the codes can only reduce the information with the entire exterior by the chain rule.

## 6. A full cut and separated receivers

Tile each spatial axis with consecutive intervals of $L$ steps leaving a remainder shorter than $L$. Use the four-dimensional boxes over the tiles, all centered on the cut in time. Take $a=1$. The interiors are disjoint, and a face touching any interior lies in that box and meets no other interior. This follows because in either direction transverse to the face its coordinate is strictly interior. In each direction spanned by the face the unit interval belongs to that box. The opposite cut belongs to the common exterior. The retained patch contribution is at most $C(V/L^3)L^2\log^2 L$. The remaining cut links number at most $CV(1/L+L/b)$, including the wall layers and the end strips.

Reveal these remaining links one at a time after the patches. At any single link, conditional on all others, the likelihood against Haar is at most $C b^3$. Indeed the six plaquette interactions give a linear field on the quaternion sphere of norm at most $6b$. A cap of angular radius $1/b$ about a maximizer has mass at least $c b^{-3}$ and the exponent on it drops by at most six. The same density bound holds after averaging over any unobserved links. Comparing to Haar bounds the conditional information about the opposite cut per link by $C\log b$. This proves the information upper bound in (2). For an arbitrary exterior receiver use the same bound provided it excludes the remaining cut links themselves and depends only on other links and private randomness. Finally, testing the square-root kernel on the square roots of the marginals and applying Jensen gives the [Schatten comparison](WILSON_AVERAGE_CUT.md#1-what-to-measure).

The cost left by the walls is extensive. Summing these estimates on a sequence with exponentially many sites in $b$ therefore does not establish a physical mass gap. Also, (1) conditions on exterior codes. Removing them can restore their full information cost.
