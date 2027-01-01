# A two-window comparison from the fine Wilson action to a single coarse electric step

[Normalized target (2)](WILSON_MK_INTERVAL.md#4-a-missing-comparison-involving-ordinary-integrals) · [Ninth-step profile](WILSON_MK_COMPARISON.md) · [Failure of normalized monotonicity](WILSON_MK_DIRECTION.md) · [Scalar checks](scripts/wilson_mk_interpolation.py) · [Record](data/wilson_mk_interpolation.json)

## 1. Bound on the original integral

Use the isotropic four-dimensional periodic $SU(2)$ Wilson action at any $0\le b\le5/2$, probability Haar, all sectors and the plaquette functions
$$
       f_0(U)=e^{b\tau(U)}/\int e^{b\tau},\quad \tau=\operatorname{Tr}/2,
       \qquad f_{j+1}=(f_j^4/\int f_j^4)^{*4}.
$$
Set
$$
 n=81920,\quad q=n/4=20480,\quad d=512,\quad a=(q-d)/2=9984 .
$$
The spatial side is $n$. Write $K$ for the ordinary symmetric physical transfer on spatial Haar space, with half spatial weights, and $Z(t)=\operatorname{Tr}K^t$. Our target is
$$
                  D_0=2\log Z(2q)-\log Z(4q).
$$
In the comparison integrals we alter only **two windows of $512$ time steps each** on the time-$2q$ ring. The two gaps of $19968$ steps remain ordinary fine Wilson transfers at the original coefficient. Write $Z_{i,j}$ for this ring integral with the first window at level $i$ and its reflected partner at level $j$ as specified in §2. In particular $Z_{0,0}=Z(2q)$. Put
$$
 R_j=\frac{Z_{j,j+1}}{\sqrt{Z_{j,j}Z_{j+1,j+1}}},\qquad
 \Theta=\sum_{j=0}^{8}\arccos R_j,\qquad
 G_j=-2\log R_j .
$$
All $0<R_j\le1$. Our analytic upper bound for review is
$$
   \boxed{\displaystyle
     D_0\le -4\log\cos(\Theta+0.0072),\qquad
            \Theta+0.0072<\pi/2 .}                                 \tag{1}
$$
In particular either of
$$
       \Theta\le0.1725,\qquad \sum_{j=0}^8 G_j\le0.0033             \tag{2}
$$
would imply $D_0<0.065013$, hence the requested upper bound on the telescoping loss since the final $D(f_{11},40)$ is nonnegative. The second test uses $\theta^2\le -2\log\cos\theta$ and Cauchy–Schwarz. The original partition differences have thus been bounded by normalized changes on two thin windows. No extensive one-plaquette Jensen error is charged. Section 4 gives a local covariance upper bound on $\Theta$, and §5 an unconditional cancellation estimate at the start of this interpolation. The bounds in (2) on its full extent remain unproved.

## 2. Actual window integrals

Let $M_j(x)$ be the product of the spatial plaquette weights $f_j$ on a cut of side $n_j=n/2^j$, and $K_j$ its symmetric one-step transfer. Thus $K_0=K$. Use $d_j=d/2^j$ for $0\le j\le9$. For a spatial origin $o\in\{0,\ldots,2^j-1\}^3$ let $\pi_{j,o}$ map a fine cut to the coarse cut on the sites $o+2^j\mathbb Z^3$ by straight ordered products of $2^j$ links per edge. Product Haar pushes to product Haar since these paths are edge disjoint. Use the open $d_j$-step kernel with no spatial weights on its two end cuts,
$$
          C_j=M_j^{-1/2}K_j^{d_j}M_j^{-1/2}.
$$
Define a kernel on the two **fine** cut variables by
$$
   B_j(x,y)=\sqrt{M_0(x)M_0(y)}\,
       \mathbb E_o C_j(\pi_{j,o}x,\pi_{j,o}y),
   \qquad A_j=K^a B_j K^a .                                      \tag{3}
$$
The origin is uniform and independent in each window before weighting the integral. In particular $A_0=K^q$. The measured $Z_{i,j}=\langle A_i,A_j\rangle_{\rm HS}$ is ordinary path gluing with the indicated modifications, integrating over all unobserved links. The endpoint half weights of the original Wilson transfer are kept throughout. Each kernel on this finite lattice is bounded and strictly positive pointwise.

**One move inside a window.** Given $o$ at level $j<9$, choose an independent $\eta\in\{0,1\}^3$ uniformly. In current lattice units use the sublattice with spatial parity $\eta$ and even time. For each face in $C_j$ retain it if its two transverse coordinates have the chosen parities. Temporal faces are included at every step in this rule. Spatial faces are used only on the strictly interior cuts. Replace $f_j$ by $f_j^4$ on retained faces and by one elsewhere.

Every surviving square belongs to a $2\times2$ tile in a coordinate plane of the chosen sublattice. Spatial tiles occur only on strictly interior even time layers. The interior edges of each tile are shared only by its four elementary squares, because one transverse parity for any different plane would be wrong. Integrating them gives a constant times $f_{j+1}$ around the tile by repeated Haar convolution. Explicitly one may set one of the four edges at its center to identity by a gauge rotation at the center, then integrate the other three by merging adjacent faces. With probability Haar the constant is $(\int f_j^4)^4$ per tile. The other retained edges form consecutive pairs on the coarse edges. Interior pairs integrate to Haar on their products, unused links give one, and fixed endpoint pairs give the prescribed straight products. There are no fixed interior edges of a tile on the window ends. Thus the new kernel, apart from a scalar independent of the cuts and offsets, is the next one with origin $o+2^j\eta$. This also works at $d_j=2$, when only temporal tiles survive. No fractional power of a boundary convolution has been used.

A common factor in either window cancels from $R_j$. The exterior stays at the original coupling throughout, and the marginal law on the fine skeleton may differ from the MK action.

## 3. A uniform estimate for the last open step

At $j=9$ there is only one coarse temporal step, on spatial side 160. The [profile record](data/wilson_mk_comparison.json) gives
$$
 \delta=\|f_9-1\|_A\le 0.0121,\qquad
    f_9=1+g,\quad g=\sum_{k\ge1}d_k c_k\chi_k,\quad
    d_k=k+1,\quad c_k\ge0,\quad \sum_{k\ge1}d_k^2c_k=\delta .
$$
In that record the deviation bounds the full norm since the series has nonnegative character coefficients and the profile adds the complete omitted norm. For any two coarse spatial arrays $x,y$, $C_9(x,y)$ integrates
$$
             \prod_{e=uv}\big(1+g(x_e h_v y_e^{-1}h_u^{-1})\big)
$$
over independent site rotations $h$ with probability Haar. We prove
$$
       \sup_{x,y}|C_9(x,y)-1|\le e^{W}-1,\qquad W<0.00710 .         \tag{4}
$$
In particular this step can sit between arbitrary positive fine kernels. A bound on the coarse periodic trace alone would not establish that fact.

Expand in selected edges. A leaf gives zero by integrating its rotation, and components on disjoint sets of vertices factor. If $W$ bounds the sum of absolute weights over all nonempty connected components of minimum degree two, the expansion is bounded in absolute deviation by $e^W-1$, by summing ordered lists and dividing by the factorial.

**Simple cycles.** A cycle of length $l$ has absolute weight at most
$$
                   \sum_{k\ge1} d_k^2 c_k^l\le \delta^l/4^{l-1}.
$$
Indeed orient the edges around the cycle using inversion invariance, and integrate the shared rotations by character orthogonality. The result is the sum of $c_k^l$ times the character around the cycle in each array, one conjugated. Put $V=160^3$. There are exactly $3V$ squares, and all other cycles have length at least six. The number of length-$l$ cycles is at most $6V5^{l-1}/(2l)$ by nonbacktracking walks with a chosen root and direction. Their combined contribution including the squares is at most
$$
               3V\delta^4/64+\frac{V\delta}{2}
                          \frac{(5\delta/4)^5}{1-5\delta/4} .
$$

**Other components.** For $m$ edges and $v$ vertices the absolute weight is at most $\delta^m2^{1-v}$. Bound the non-tree factors by $\delta$ and integrate the absolute tree factors by removing leaves, using $\|g\|_1\le\|g\|_2\le\delta/2$. Here $v\le m-1$, $v\ge4$ and $m\ge7$. In fact in this simple bipartite lattice the only possible noncycle of minimum degree two with $m\le6$ would be $K_{2,3}$. Two distinct vertices have at most two common neighbors, excluding it.

For counting, use independent bond percolation at parameter $p=1/5$ on the spatial graph. A particular such connected edge set containing a root is its exact open component with probability at least $p^m(1-p)^{6v-2m}$, since at most $6v-2m$ other incident edges need to be closed. The events for different sets at this root are disjoint. Their sum is at most the probability $r=1-(1-p)^6-6p(1-p)^5$ of root degree at least two. Sum over roots with weight $1/v$. The required sum is bounded by
$$
      Vr\max_{m\ge7,\ 4\le v\le m-1}
           \frac{(\delta/p)^m}{v\,2^{v-1}(1-p)^{6v-2m}}
       =\frac{Vr(\delta/p)^7}{6\cdot2^5(1-p)^{22}} .
$$
For fixed $m$ the ratio increases in $v$ since $v/(v+1)>2(1-p)^6$. At $v=m-1$ it decreases in $m$ since $\delta/(2p(1-p)^4)<1$. Adding the bounds proves (4).

**From the local estimate to (1).** Let $w=K^a\sqrt{M_0}$. Averaging (4) over origins and multiplying by the nonnegative kernel of $K^a$ on both sides gives
$$
           |A_9(x,y)-w(x)w(y)|\le(e^W-1)w(x)w(y).
$$
The Hilbert–Schmidt angle between $A_9$ and the rank-one kernel $w\otimes w$ is at most $\arcsin(e^W-1)<0.0072$, by the distance to the line through $A_9$ and positivity of their inner product. The angle from $A_0$ to this rank-one kernel is at most $\Theta+0.0072$ by the triangle inequality on the unit sphere. Test $K^q/\sqrt{Z(2q)}$ between the two unit vectors $w/\|w\|$. The fourth power of the resulting matrix element is bounded by the fourth power of the Schatten 4-norm, which is $Z(4q)/Z(2q)^2$. This proves (1).

## 4. A covariance between separated changes of the action

Fix $0\le j<9$. On the faces in $C_j$ let $s_p=4\mathbf1_{\{p\text{ retained}\}}-1$, according to §2. In each open window use the weight
$$
          \prod_p f_j(U_p)^{1+v s_p}\ \exp[v(1-v)H_j],
          \qquad 0\le v\le1 .
$$
Here $H_j$ is zero or a bounded gauge-invariant correction, even under temporal reflection of the window. Section 5 uses only a sum of spatial plaquette terms near its ends. Form $A_j(v)$ by (3) with this replacement and the additional average over $\eta$, taken **before** normalizing. Then $A_j(0)=A_j$ and $A_j(1)$ is a positive scalar times $A_{j+1}$. The score, meaning the derivative of the log weight, is
$$
              S_{j,v}=\sum_p s_p\log f_j(U_p)+(1-2v)H_j.
$$

Let $\mathcal Z_j(v,u)=\langle A_j(v),A_j(u)\rangle_{\rm HS}$. The two arcs are reflected copies with separate interpolation parameters and separate offsets. Expectations include the offsets with the weights in the integral. Differentiating this finite integral gives
$$
 \partial_v\partial_u\log\mathcal Z_j(v,u)
    =\operatorname{Cov}_{v,u}(S_{j,v},\theta S_{j,u}),
$$
where $\theta$ places the second observable on the reflected arc. All weights are positive and smooth in the parameters on a compact space. Integration on the square gives **exactly**
$$
  G_j=\int_0^1\int_0^1\operatorname{Cov}_{v,u}(S_{j,v},\theta S_{j,u})\,dv\,du .
                                                                    \tag{5}
$$
Indeed the log ratio at the four corners is $\log[\mathcal Z_j(0,0)\mathcal Z_j(1,1)/\mathcal Z_j(0,1)^2]$. The covariance at unequal parameters can have either sign for purposes of the estimate. Controlling the integrated positive part would suffice.

At equal parameters the covariance is nonnegative. With $\widehat A=A/\|A\|_{\rm HS}$, the same derivative formula gives
$$
 \operatorname{Cov}_{v,v}(S_{j,v},\theta S_{j,v})
   =\frac{\|A'_j(v)\|_{\rm HS}^2}{\|A_j(v)\|_{\rm HS}^2}
    -\frac{\langle A'_j(v),A_j(v)\rangle_{\rm HS}^2}{\|A_j(v)\|_{\rm HS}^4}
   =\|\widehat A'_j(v)\|_{\rm HS}^2 .
$$
Equivalently this is the variance of the conditional mean of one score given the two gluing cuts, by conditional independence and reflection of the arcs. Bounding angle by curve length yields
$$
         \Theta\le \sum_{j=0}^8\int_0^1
             \sqrt{\operatorname{Cov}_{v,v}(S_{j,v},\theta S_{j,v})}\,dv .
                                                                    \tag{6}
$$
This uses positivity of the path weights. It requires no positivity as operators for kernels built from noninteger powers. The modified plaquettes in the two scores are separated by at least $2a$ ordinary time steps. Only scores inside the windows occur, with no derivative on the two long exterior paths.

## 5. A small initial derivative on the original Wilson lattice

There is a choice of the local correction for which the initial derivative of the normalized first amplitude is unconditionally below $4\cdot10^{-12}$. The mechanism is cancellation in the direction of the change of action itself.

At $v=0$ the parity $\eta$ is uniform even given the current links and $o$. Each temporal face is retained with probability $1/4$. A spatial face on an interior cut $r$ is retained with probability $1/2$ at even $r$ and zero otherwise. Thus the uncorrected mean score over $\eta$ is
$$
            \sum_{r=1}^{d_j-1}(-1)^r V_j(X_r),\qquad
                  V_j(x)=\log M_j(x)
$$
for the current spatial arrays $X_r$. For $d_j\ge8$ set
$$
\begin{split}
 c_r&=2^{-8}(-1)^r\sum_{h=0}^{8}\binom8h
                     \mathbf1_{\{0\le r-h\le d_j-8\}},\\
 H_j&=\sum_{r=0}^{d_j}
        (c_r-(-1)^r\mathbf1_{\{1\le r<d_j\}})V_j(X_r).
\end{split}
$$
For $d_j<8$ take $H_j=0$. The correction for $d_j\ge8$ is reflection symmetric since $d_j$ is even. It is supported within seven steps of the two ends. It leaves both endpoint integrals of the interpolation unchanged. At $v=0$ the corrected score after the parity average is
$$
       2^{-8}\sum_{\ell=0}^{d_j-8}(-1)^\ell
                 \sum_{h=0}^8(-1)^h\binom8h V_j(X_{\ell+h}).
$$

For this calculation temporarily multiply the open window on both sides by $M_j^{1/2}$ on its own lattice. In an orthonormal real eigenbasis of $K_j$ with eigenvalues $\lambda_i\ge0$, the derivative of this kernel at zero has entries
$$
 2^{-8}(V_j)_{ik}(\lambda_i-\lambda_k)^8
    \sum_{\ell=0}^{d_j-8}(-1)^\ell \lambda_i^\ell\lambda_k^{d_j-8-\ell}.
                                                                    \tag{7}
$$
Indeed an insertion at $r$ is $K_j^r V_j K_j^{d_j-r}$ with $V_j$ acting by multiplication. The eigenvalues are nonnegative by temporal character positivity and gauge projection, as in [the transfer argument](WILSON_MK_INTERVAL.md#3-gap-for-the-action-produced-by-the-recursion). Formula (7) annihilates every equal-eigenvalue block.

For $j=0$ the half weights used in (7) are exactly those in (3), and the exterior powers commute with $K_0$. Thus $A'_0(0)$ has entries (7) times $(\lambda_i\lambda_k)^a$, and it is orthogonal to $A_0=K^q$. Let $u=\max(\lambda_i,\lambda_k)>0$ and $t=\min(\lambda_i,\lambda_k)/u$. The alternating sum in (7) has absolute value at most $u^{d-8}$ by ordering its terms from the larger end. Zero eigenvalues contribute nothing to $A'_0(0)$. Consequently
$$
 |(A'_0(0))_{ik}|
  \le 2^{-8}|(V_0)_{ik}|u^q t^a(1-t)^8
  \le 2^{-8}|(V_0)_{ik}|u^q\left(\frac{8}{a+8}\right)^8 ,
$$
using the maximum at $t=a/(a+8)$. A constant in $V_0$ drops out of (7), so take it to be the sum of $3n^3$ terms $b\tau(U_p)$ with $\tau=\operatorname{Tr}/2$. Its multiplication operator has norm at most $3bn^3$. Sum squares using $u^{2q}\le\lambda_i^{2q}+\lambda_k^{2q}$ and the row and column norm bounds on $V_0$. Dividing by $\sqrt{Z(2q)}$ gives
$$
             \|\widehat A'_0(0)\|_{\rm HS}
          \le \sqrt{2}\,(3bn^3)\,2^{-8}
                 \left(\frac{8}{a+8}\right)^8
          <4\cdot10^{-12}.                                        \tag{8}
$$
For the first window this estimate is $O(bn^{-5})$ more generally when $a$ is proportional to $n$ and $d\ge8$ is even. The argument for (8) uses exact commutation of the exterior with the unperturbed window transfer. For later windows the fine exterior need not commute with the current transfer after restriction to the coarse links.

## 6. Scope and replay

Run `python3 -B scripts/wilson_mk_interpolation.py` from the repository root to reproduce [the scalar record](data/wilson_mk_interpolation.json). The script reads the [ninth profile](data/wilson_mk_comparison.json) computed by the [interval and comparison check](WILSON_MK_COMPARISON.md). It uses rational arithmetic with $e^W-1\le W/(1-W)$, alternating Taylor bounds for the angular tests and $\sqrt2<10/7$ for (8).

Equations (1), (5) and (6) reduce an upper bound on the **original** Wilson integral to mixed ring integrals with local changes. The estimates (4) and (8) control the terminal open step and one initial response. Even a zero initial derivative would give no bound on the rest of the interpolation without further information. The mixed integrals in (2) remain to be controlled. In particular this gives no gap at $b=5/2$ and no continuum estimate at increasing depth.
