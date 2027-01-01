# The compact regular recursion with running radial pins

26 December 2026 · Proof for review using the analytic estimates linked below · [Fixed orders](WILSON_ISOTROPIC_COEFFICIENTS.md) · [Smooth response](WILSON_SYM27_RESPONSE.md) · [Compact reference](WILSON_SYM27_COMPACT_REFERENCE.md) · [Decreasing parameter](WILSON_SYM27_RUNNING_ERROR.md)

## 1. Statement and analytic dependencies

Use [the marked radial rule](WILSON_EXTERIOR_MARKS.md) with [the witness tests](WILSON_REGIONAL_INSERTIONS.md#2-a-local-test-with-a-strict-backward-margin), and the finite-order $b_{i+1}=b_i+\lambda_i(b_i)$, $D_i$ and $d_i$ of the first link. This note treats the **regular compact part** of the Haar integral exactly, including the local contribution beyond the retained orders. It gives the real estimate for transporting this particular correction. We do not assume that a general smooth quantum remainder has a convergent word expansion, or that a bound for its absolute values gives the same bound for its derivatives.

The analytic inputs from the earlier polar work are the following estimates and their proofs.

* [Deterministic smooth transport (2)–(3)](WILSON_SYM27_SMOOTH_TRANSPORT.md#1-statement) on gauge-invariant densities with four derivatives, including its clamping comparison.
* [The five response estimates (4)](WILSON_SYM27_RESPONSE.md#1-setting-and-norms), using a uniformly positive regular pivot and bounded exponential derivative arrays of the scaled interaction, and their [compact version](WILSON_SYM27_COMPACT_REFERENCE.md#2-estimates-on-the-compact-law).
* The [anchored real Laplace estimate](WILSON_SYM27_EXACT_STEP.md#2-keeping-the-error-of-a-single-density) and the [finite-dimensional flux induction](WILSON_SYM27_RUNNING_ERROR.md#4-two-different-recursions).

We detail why their inputs hold and what changes in applying them. The claim incorporates these analytic arguments. A failure of one of those estimates would require rechecking this conclusion. No quantitative upper bound on a sufficient starting order or coupling is inferred from the numerical examples for a different kernel.

Write $N(f)$ for the sum of derivative norms of a single translated density through order four, with the suprema over the regular domain taken inside the slot sums, weights $e^{s\max_j|e_j|}$ for slots $e_j$, and the absolute supremum for the value. Add the suprema through orders one and two weighted by $e^{S\,\mathrm{diam}(0,e_1,\ldots,e_j)}$ for $J(f)$, with $s=S/1000$. Use ordered left derivatives and the successive phase domains of the response proof. All have a common small regular domain. For a density $f$ write $m(f)$ for its Hessian at identity on infinitesimal constant abelian fluxes in the six coordinate planes, a symmetric matrix. The letter $m$ also denotes mean-dependent pin precision when its argument is a length. No rotational invariance of an individual $f$ is required.

**Result.** For sufficiently large fixed $P$, all runs with $b_i\ge b_*$ admit volume-independent real $d_i^{\rm rem}$ and densities $f_i$ based at their own cells, $f_0=0$, satisfying
$$
                 J(f_i)+|d_i^{\rm rem}|\le C_P b_i^{1-P}.              \tag{1}
$$
On the regular cover the compact fluctuation step, including $f_i$ in its exponent, takes
$$
 b_i A_i+D_i(\cdot;b_i)+\sum_y f_{i,y}
   \ \longmapsto\
 M(d_i+d_i^{\rm rem})+b_{i+1} A_{i+1}
                   +D_{i+1}(\cdot;b_{i+1})+\sum_x f_{i+1,x} .         \tag{2}
$$
The convention is equality after assigning log densities to anchors and matching by signed transfers. The common one-step Gaussian and Haar factor $\mathcal N_b$ has been removed. There is no omitted $M b^{-P}$ term. On a torus the comparison of the two prescriptions has a winding cost $O(M e^{-s' m_{\min}})$ for a positive rate, with shortest period $m_{\min}$. There is also a local formulation at holes in §5.

In particular, after the scalar coefficient and the order-one zero-marginal interaction $D_{i,0}$ have been retained, the true **regular** correction in (2) has $J$ norm $O_P(1/b_i)$ per anchor. The prescription for the inverse coupling obeys $b_{i+1}-b_i=\lambda_{i,0}+O_P(1/b_i)$ uniformly. For the full integral further terms from noncompact events and marks are essential.

## 2. Checking the analytic estimates for this rule

### 2.1 Deterministic transport

In a group of $a$ steps let $L=2^a$ and $W_\xi$ be the derivative of the fine curvature at an offset $\xi$ in the final cell as a function of final links, at identity. For its absolute kernel row sum at a fixed small exponential rate $s$ we have
$$
 \max_\xi |W_\xi|_s\le C L^{-2},\quad
 \|\,|W_\xi|_s\,\|_{\ell^2_\xi}\le C,\quad
 \|\,|W_\xi|_s\,\|_{\ell^4_\xi}\le C/L,\quad
 \|\,|W_{\xi+e_j}-W_\xi|_s\,\|_{\ell^2_\xi}\le C/L.                     \tag{3}
$$
The first is the [absolute word estimate](WILSON_STATIONARY_WORDS.md#1-result) at degree one, or the face-to-face linear estimate followed by curl. The next two use $L^4$ offsets. The last uses the [full difference array (4)](WILSON_ISOTROPIC_APPROACH.md#2-quadratic-estimates-at-arbitrary-length) followed by Fourier contour displacement and summation over the cells at a smaller exponent. It includes the translated cell at a wrap. The exponent in (3) is independent of $L$. Also maximum chord at the bottom is bounded by $C L^{-2}$ times the terminal maximum on a common small domain by the stationary theorem.

These are the model-dependent inputs of [the smooth-transport proof §3](WILSON_SYM27_SMOOTH_TRANSPORT.md). The bounded number of intermediate interpolations have all fixed derivative bounds with exponential tails on smaller domains by the one-step words. On a fixed group, left displacements of size at most $r$ per link add $O_L(r)$ to the bounds for the unperturbed map, by those derivatives. Use the same internal trees for the group and its prefixes. The clamping and per-anchor rooting of that proof require only the plaquette bound and gauge invariance. In particular its highest derivative estimates sum over $\xi$ with exponents $2,4,4$ at third order and four $4$'s at fourth order. This gives the diagonal factors $C_s L^{-2}$ and $C_s L^{-4}$. Its flat Hessian estimate on the kernel of $m$ uses the last estimate in (3) and gives $C_s/L$. Preservation of $m$ follows from dividing all infinitesimal face angles by $L^2$ and summing $L^4$ offsets. No longitudinal interpolation estimate in a fixed global frame is needed. The remaining terms below the diagonal and the errors $O_L(d+r)$ on the chord domain of radius $d$ are exactly those in the smooth calculation. Choose $L$ large after $s$, then the weights in its equivalent norm $Z$, then $d,r$ small, with the strict margins for all partial groups. This gives the same contraction on centered zero-flux densities. The five derivative version on transported tests follows by using four $\ell^4$ bounds and one supremum for the top term.

### 2.2 The actual compact potential

Put $b=b_i$, $t=b^{-1/2}$. Use the compact integration with factors $\chi(t y_f)$ of [the cut calculation (6)](WILSON_MARKED_FLUCTUATIONS.md#3-regular-integral-on-the-exterior). On a regular output there are no holes. Write $U(X)$ for the free links at displacement $X$ from the actual stationary interpolation. Let $F$ be the classical change of $A_i+p$, $H$ its pivot, $\mathcal R$ the exact sum of the radial logs as in [the coefficient calculation (3)](WILSON_ISOTROPIC_COEFFICIENTS.md#2-normalizer-and-local-graph-inputs), and $G_{\rm H}$ the negative log Haar Jacobian. Use the centered potential
$$
 \begin{aligned}
 \Psi(y)&=\tfrac12 y^t H y+R_t(y),\\
 R_t(y)&=b(F(t y)-\tfrac12 t^2 y^t H y)+G_{\rm H}(t y)\\
       &\quad+(D_i+\mathcal R)(U(t y);b)-(D_i+\mathcal R)(U(0);b).
 \end{aligned}                                                         \tag{4}
$$
Subtract the classical Taylor polynomial **at every density** through order two, including its own linear term, for the assignment of $R_t$. Their summed linear term vanishes. Use the base of each outgoing pin for the radial logarithm. The omitted constant $\mathcal R(U(0);b)$ is restored below. Interpolate by $u R_t$, $0\le u\le1$.

Uniform positivity, exponential Hessian rows and order $O(t)$ gradient at the origin follow from (2) of the cut proof and its §3. The estimates hold along the interpolation and with the additional tilt $\rho\sum f_{i,y}$ when $J(f_i)\le1$, $0\le\rho\le1$. Terms constant in the vectors can be subtracted from the tilt for its derivatives. For example, at two differentiated input slots the sum over anchors is bounded by a polynomial in their separation times $e^{-S\,\mathrm{dist}}J(f_i)$ using the strong diameter weight. On projection this gives the rate $1.9 S$ in output units, with factor $t^2$ for two vector derivatives. The radial terms are fixed-stencil analytic functions on the compact tube where the mean is bounded away from zero. Their derivatives of any fixed order are bounded uniformly at large $b$ by the actual endpoint expansion with derivative remainder. This also gives all the bounds for mixed external derivatives of the corresponding anchored terms in (4). The classical Taylor subtraction leaves $b t^3=t$ times a bounded array contracted against three coordinates, using the integral remainder. The first unscaled derivative of the corrections has a factor $t$ in vector coordinates. Fixed moments and the differentiated analogues therefore have the required bounds.

For clarity, the compact factors do not require an external derivative estimate on a moving nonsmooth boundary. They are independent of the external field in the vector chart. The weighted moment argument of [the surface proof §2](WILSON_MARKED_FLUCTUATIONS.md#2-a-surface-inequality-with-no-factor-of-the-volume) gives bounded means. The same convexity lower bound for the full potential with a linear tilt gives uniformly bounded scalar variances by the gradient diffusion estimate of [the response proof §2.2](WILSON_SYM27_RESPONSE.md#22-mixing-estimate). Integrating the tilted variance twice yields the centered subgaussian estimate. The compact barrier has nonnegative diagonal Hessian and commutes with the scalar spatial weights. One can apply the estimate on smooth inner convex balls with Neumann boundary, or use global convex radial continuations of the barrier and a strongly convex extension of the regular part as in the cited compact proof. For the former the second fundamental form in the integrated differentiated equation has nonnegative sign. The product case follows by summing face contributions or convex smooth approximation. Thus the weighted covariance bounds used in that proof hold on the compact product. Derivatives of the barrier in any fixed moment are $O(e^{-c b})$. Indeed where its value is $\le C b$, polynomial derivative bounds combine with the subgaussian tail at $|y_f|\ge r/(2t)$. In the rest use the conditional estimate of [the regional proof §6](WILSON_REGIONAL_INSERTIONS.md#6-regularity-of-a-disappearing-contribution), with $C$ sufficiently large.

Consequently the response proof applies to (4) with the compact changes of [the compact proof §3](WILSON_SYM27_COMPACT_REFERENCE.md#3-the-compact-regular-recursion). In particular for
$$
 K_i f=\int_0^1\sum_{\xi\in\{0,1\}^4}
             \langle f_\xi(U(t y))\rangle_{\rho f}\,d\rho
$$
and $K_i^0$ with $\rho=0$, one has
$$
 \begin{aligned}
 N(K_i^0 f)&\le C_P N(f),\qquad
 N(K_i f-K_i^0 f)\le C_P b J(f)^{5/4},\\
 J(K_i f)&\le C_P J(f)^{9/10}N(f)^{1/10}+C_P b J(f)^{5/4},\\
 N_{\le2}(K_i^0 f-\mathcal P_i f)&\le C_P b^{-1} N(f).
 \end{aligned}                                                         \tag{5}
$$
Here $\mathcal P_i$ on densities sums the 16 offsets. For orders one through four the direct derivative in the expectation of $K_i^0$ costs the fixed-displacement pullback norm and the difference costs $C_P t N(f)$. In the proof of the last assertion the derivative of the law supplies a centered score, and the anchored observable minus its value at zero has first-moment size $O(t)$ using one additional slot. At the highest order a differentiated law leaves at most three slots on that observable. The fourth-derivative smoothing estimate of the cited proof changes to physical links for one derivative. The extra barrier derivative then has the exponentially small moments just established. This is the reason the argument uses a smooth compact factor instead of a sharp tube restriction. No fifth derivative of $f$ is required in (5).


## 3. An anchored source of order $b^{-P}$

Here and in (2) all constants per site include the exact compact Gaussian at the current $b$. In scaled variables let $Z_H^\chi$ be the Gaussian integral with pivot $H$ and the compact factors. At fixed finite volume one has the identity
$$
 \begin{aligned}
 -\log Z_H^\chi
   =-49M\log h_b+
       \tfrac12\int_0^1\sum_{a,d}(H-I)_{ad}
                          \langle y_a y_d\rangle_{v}\,dv ,
 \end{aligned}                                                         \tag{6}
$$
where $H_v=I+v(H-I)$ is the interpolated Gaussian pivot, $a,d$ are scalar slots and $h_b$ is the compact identity integral on one vector from [the regional calculation §4](WILSON_REGIONAL_INSERTIONS.md#4-a-reference-and-the-exact-local-correction). Integration by parts replaces the moment in (6) by
$$
     (H_v^{-1})_{ad}
      -\sum_l(H_v^{-1})_{al}
           \langle t\,\partial_l\theta(t y)\,y_d\rangle_v .
$$
Thus the power expansion is the usual half log determinant, with a further anchored correction exponentially small in $b$. Keep both the correction and the $h_b$ term, at the first slot or free vector base respectively.

The regular log change beyond (6), with the leading stationary constant removed, is exactly the sum of
$$
       D_i(U(0);b)+\mathcal R(U(0);b)
          +\sum_x\int_0^1 \langle R_{t,x}\rangle_u\,du
          +\sum_x(K_i f_i)_x .                                      \tag{7}
$$
For local expectations on the cover take limits with the other vector coordinates frozen at zero outside increasing balls. The exponential convergence on smaller balls for localized products follows by interpolation with a decoupled complement and the weighted covariance estimate. In detail the change in the $L^2$ norm of a gradient at a slot is bounded by an exponential of the distance to the cut, times a common constant, by the mixed Hessian rows and coordinate moments. A gradient localized at the test anchor paired with this change in the covariance bound costs $C e^{-c l}$ for cut distance $l$. The barrier is the same throughout the interpolation. The argument applies also to finite products and scalar derivatives through the normalized moment formulas, as in [the response proof §2.3](WILSON_SYM27_RESPONSE.md#23-infinite-volume-interpretation).

Use the first-slot density of (6) and the original bases of (7). Subtract from (6) and the first three terms of (7) their formal contributions below $t^{2P}$. Their remaining density $r_{i,x}$ satisfies
$$
                         J(r_{i,0})\le C_P b^{-P}.                   \tag{8}
$$
We specify the changes from the anchored Laplace calculation. Expand the exact radial logarithms by (3) of [the fixed-order proof](WILSON_ISOTROPIC_COEFFICIENTS.md#2-normalizer-and-local-graph-inputs) in both the outside constant and in the centered term. A remainder in the centered term in an integration by parts is an **insertion** with its full factor $b^{-P}$, even though the normalized measure itself still uses the exact radial term. The same applies in its derivatives. Integrate by parts starting with the one anchored $R_{t,x}$ against the pivot inverse as in [§2 of the anchored proof](WILSON_SYM27_EXACT_STEP.md#2-keeping-the-error-of-a-single-density). Each new vertex is joined to an existing slot by an inverse. A barrier derivative stops the recursion with an exponentially small moment. A centered correction derivative in $y$ costs at least one power of $t$, as does the differentiated classical remainder. At finite order every terminal error has the indicated $t^{2P}$ or a stronger bound. Its remaining product and first vector derivatives have all fixed moments, summed over attached slots with exponential weights from the anchor, by Taylor's formula and the regular derivative arrays. The exact normalized expectations are retained on such errors. Fixed external derivatives of the errors preserve these estimates or insert differentiated scores in a cumulant with the rooted term. For a slot at distance $l$ either a direct array has a displacement comparable to $l$, or the at most four scores and the anchored factor can be separated across an empty radial interval of length comparable to $l$. Truncate the moment tails to less than a quarter of that width and use the weighted covariance bound across the interval, expanding the cumulant into products with the corresponding decoupled part zero. This gives exponential summability at a fixed decreased rate as in the cited anchor calculation. The terms of (6) containing the barrier obey the same estimates. Choose $S$ small enough for both parts of $J$ after this fixed operation. This proves (8) and gives the formal coefficients (4) of the fixed-order proof, with the correct order-one normalizer.

The matching of those coefficients gives the polynomial part of (2) by [the triangular identity (5)](WILSON_ISOTROPIC_COEFFICIENTS.md#3-the-triangular-recursion-and-its-rate). Put
$$
 \begin{aligned}
   B_i^{\rm tail}
     &=[D_{i+1}(\cdot;b+\lambda_i(b))]_{(1/b)^{<P}}
                      -D_{i+1}(\cdot;b+\lambda_i(b)),\\
   u_i&=r_{i,0}+(B_i^{\rm tail})_0+K_i f_i,\\
        d_i^{\rm rem}&=u_i(1),\qquad f_{i+1}=u_i-d_i^{\rm rem}.        \tag{9}
 \end{aligned}
$$
The subscript 0 is the density at the origin. The bracket means powers of degree $<P$ in the Taylor expansion in $1/b$. The difference of the truncated and full *output* interaction has the indicated positive sign in $u_i$. Its $J$ bound is $C_P b^{-P}$ by the uniform regular coefficients. No estimate by a small scalar per cell is used in place of this function. These definitions prove the regular identity (2), provisionally for as long as the compact response applies.

## 4. The cumulative flux direction

We close the estimates for all $b_i$ above a fixed threshold, with no condition on the ratio of the last $b_i$ to the first. Let $x_i=b_i+h_i$ with $h_i$ of [the radial one-loop calculation](WILSON_ISOTROPIC_LOOP.md#1-result). Increase the threshold so that
$$
          x_i=b_i+O(1),\qquad
            \sigma=\kappa/2\le x_i-x_{i+1}\le2\kappa.
$$
The number $\sigma$ is independent of $P$. The bound on the $1/b_i$ coefficient of transport in the flux subspace must be fixed independently of $P$ too.

For any symmetric six-by-six matrix $M_0$ let $\mathcal T_0 M_0$ be the density $\tfrac12\sum_{p,q}(M_0)_{pq}\langle F_p,F_q\rangle$ on the six based imaginary faces. Define $\mathcal T_{i+1} M_0=\mathcal P_i\mathcal T_i M_0$. Each has flux matrix $M_0$. The bounds through order five at a small fixed exponential rate independent of $P$ are $C|M_0|$ by §2.1 and the uniform inhomogeneous group estimate of [the test construction §3](WILSON_SYM27_RUNNING_ERROR.md#3-transported-tests-independent-of-the-order). For this application choose the fifth-derivative norm weight after those through four. Its top contribution uses the small cell factor in (3), and the remaining bounded linear terms involve only the preceding derivatives. Apply on a fixed small domain determined by the classical family. Later choose the regular response domains inside this one.

There is one essential correction to the earlier first-order formula for these tests. Let
$a(X)=\sum_\xi(\mathcal T_i M_0)_\xi(U(X))$,
$G=H^{-1}$ and use derivatives at zero displacement. Then
$$
 \begin{aligned}
 \mathcal L_i a
   =\tfrac12\sum_{h,l}G_{hl}a_{hl}
       -\sum_{h,l}a_hG_{hl}
           \left((D_{i,0}+\mathcal R_0)_l
                      +\tfrac12\sum_{p,q} F_{lpq}G_{pq}\right),
 \qquad
 \mathcal R_0=-\tfrac32\sum_e\log r(t_e).                            \tag{10}
 \end{aligned}
$$
Here $F$ denotes the centered classical action of (4). All link sums in (10) are anchored by derivatives of $a$. With two external derivatives they remain exponentially summable at fixed positive radii using only the classical data, $D_{i,0}$ and $\mathcal R_0$. In particular $|m(\mathcal L_i a)|\le C_1 |M_0|$ with $C_1$ independent of $P$. Use the same $D_{i,0}$ in all truncations. The Haar log has zero first derivative at the origin.

For clarity, in the linear expectation of $a(t y)$, integration by parts for $\langle y_h\rangle$ replaces it by the negative inverse pivot applied to the expected regular gradient beyond the quadratic, plus the exponentially small barrier error. The order-$t$ derivative of that regular part is precisely
$t((D_{i,0}+\mathcal R_0)_l+\tfrac12\sum_{p,q} F_{lpq} y_p y_q)$.
In this term and the quadratic term of $a$ use $\langle y_p y_q\rangle=G_{pq}+O_P(t)$ from one more integration by parts. The remainders after local summation and two external derivatives are $O_P(t^3)|M_0|$ in the expectation, by the five derivatives of the tests and the score bounds from §3. Thus
$$
 \begin{aligned}
    N((K_i^0-\mathcal P_i)\mathcal T_i M_0)&\le C_P t|M_0|,\\
    |m((K_i^0-\mathcal P_i)\mathcal T_i M_0)|
                         &\le (C_1/b_i+C_P b_i^{-3/2})|M_0| .         \tag{11}
 \end{aligned}
$$
The first line also follows by comparing direct derivatives with their values at zero using the fifth slot. These are estimates for the exact compact expectation.

We give the uniform induction to make clear which constants may grow with the order. Put $p_i=|m(f_i)|$, $g_i=f_i-\mathcal T_i m(f_i)$ and provisionally $J(f_i)\le A x_i^{1-P}$. Choose $P\ge24$. For large enough $b_*$ the nonlinear term in (5) is bounded by $x_i^{-P}$ because $1+5(1-P)/4<-P$. From (5) and (11) we get
$$
 p_{i+1}\le (1+C_2/x_i)p_i+C_P x_i^{-1}N(g_i)+C_P x_i^{-P},            \tag{12}
$$
where $C_2=2(C_1+1)$ works independently of $P$. For the zero-flux component project each step by subtracting its value at identity and its $\mathcal T_{i+1}$ flux part. On a centered zero-flux input the projection of the linear average differs from the centered average by $O_P(x_i^{-1})N(g_i)$ in the weak norm by (5). The contribution of the old test part after projection is at most $C_P x_i^{-1/2} p_i$ by (11).

Use the grouped homogeneous comparison of [the response proof §7](WILSON_SYM27_RESPONSE.md#7-consecutive-steps). The product of the bounded number of linear averages has direct-derivative errors at most $O_P(x_i^{-1/2})N$ and flat Hessian error $O_P(x_i^{-1})N$. This follows by telescoping the direct estimates in (5) and their two-derivative version, keeping the group length fixed. The projected-away terms cost the preceding $O_P(x_i^{-1})N$ on the zero-flux input. With (3) and the triangular norm $Z$ a full aligned group therefore gives
$$
 Z(g_{i+a})\le\tfrac12 Z(g_i)+C_P\sum_{l=i}^{i+a-1}
                         (x_l^{-1/2}p_l+x_l^{-P}).
$$
The same bound on a prefix uses $C_P$ instead of $1/2$. The finite intermediate domains are the backward images with the fixed allowed displacements and a margin, as in the cited proof. No assertion that a one-step interpolation shrinks every maximum is needed.

Choose $P$ so $(P-1)\sigma>C_2+2$ as well. Assuming $p_l\le K x_l^{1-P}$ through the previous index, summing the geometric group bound gives
$N(g_i)\le C_P(K x_i^{1/2-P}+x_i^{-P})$.
The estimate at $i$ uses only earlier sources. Substitution in (12) and
$$
             x_{i+1}^{1-P}\ge x_i^{1-P}+(P-1)\sigma x_i^{-P}
$$
close the scalar induction after taking $K$ sufficiently large and then the threshold large. The resulting weak bound for $f_i$ uses constants independent of $A$. The second line of (5) and (8)–(9) give the strong bound at the next index with coefficient at most $C_{P,K}(A^{9/10}+1)$. Choose $A$ larger than this expression and increase the threshold last. Starting at zero proves (1), including the constants by $|K_i f_i|\le16N_0(f_i)$. In particular the order $P$ was not required to dominate an arbitrary constant depending on that same order.


## 5. Localization near prescribed output marks

For general states use the clipped $D_i^{\rm ext}$ and the largest regular clamp $f_{i,y}^\#$ from [the local comparison §6](WILSON_MARKED_FLUCTUATIONS.md#6-a-more-general-incoming-correction). The clamping hypotheses there follow from the telescoping consecutive-cube estimate [in the smooth proof §2](WILSON_SYM27_SMOOTH_TRANSPORT.md#2-local-comparison-with-the-flat-field) on the common inner domain, using the bounds (1) on a slightly larger domain. Fix any desired rate $D_*>0$. Use range $N=\lceil C_* b\rceil$ as in [the regional calculation §4](WILSON_REGIONAL_INSERTIONS.md#4-a-reference-and-the-exact-local-correction). In this paragraph denote finite-range quantities by a superscript $N$ where necessary, using the compact law with identity Gaussian vectors on the excluded cells as there. Take all periods at least a sufficiently large fixed multiple of $N$.

For a prescribed $V,\Gamma'$ satisfying the witness condition, put
$$
 \begin{aligned}
 L_i(U,\Gamma)&=b_i\mathcal B_i(U,\Gamma)+D_i^{\rm ext}(U;b_i)
                                               +\sum_y f_{i,y}^\#(U),\\
 C_A&=D_i^N(\bar U;b)+\mathcal R_A(0)+F^A(0),\\
 E_{\rm norm}&=C_A-\log Z
     -\{M(d_i(b)+d_i^{\rm rem})+L_{i+1}(V,\Gamma')
                                  -b\,\mathcal B_{i+1}(V,\Gamma')\}.
 \end{aligned}                                                        \tag{13}
$$
Here $Z$ is the normalization on **all** vectors for $\Psi=\Psi_A+\tfrac12\sum_{f\notin A}|y_f|^2$ including $\chi$ everywhere, and $F^A$ is the active tilt before subtraction. Thus the excluded vectors contribute their actual $h_b$ factors. There are local functions $e_x(V,\Gamma')$ reading only within distance $C N$ of $x$, with
$$
 \begin{aligned}
 |E_{\rm norm}-\sum_x e_x|&\le M e^{-D_* b},\\
 |e_x|&\le C e^{-s' d(x,\Gamma')}\mathbf1_{\{d(x,\Gamma')\le C N\}} .
 \end{aligned}                                                         \tag{14}
$$
For empty marks use $e_x=0$. In particular the remaining normalization discrepancy in a component is $O(|\Gamma'|)$ there. This is the scalar log needed for the local insertion, with sign $-E_{\rm norm}$ in the weight.

Here is the local comparison. Compute $-\log Z$ by the interpolations (6)–(7) on the active coordinates, restoring the subtracted constants only once. In the centered classical differences subtract linear and quadratic Taylor terms at each anchor even near a cut. Thus the factor $b$ on the scaled difference always comes with at least two scaled vector factors. All reference local tests and gradients used in the interpolations have uniform moments and exponential tails, including the exact radial terms on regular stencils. At each anchor compute the same interpolations with only a ball of radius $N$ active and exterior vectors set to zero. This changes expectations by at most $C e^{-s' N}$ by the decoupling argument after (7). Use the covers or the local embedded patches for that calculation. The prescribed clamps on the active law are independent of the vectors.

At an anchor at distance $l$ from output marks beyond the fixed collar, complete a regular cube on the cover of radius a small fixed multiple of $\min(l,N)$. On a smaller cube the actual and completed potential coefficients, and their vector gradients in the required moments, differ by $C e^{-s'\min(l,N)}$. Use the exponential derivative rows and the common-clamp comparison for the tilt. In the scaled difference the classical constant and linear pieces are already subtracted. Interpolate the potentials restricted to a common smaller cube. Every intermediate Hessian has the same lower bound. The weighted covariance estimate, or its unweighted version after absorbing the polynomial number of sites into a reduced rate, gives the same exponential comparison for local expectations. On a regular torus without holes the identical argument uses a fraction of the shortest period, giving the winding comparison in §1 when not truncating at $N$.

The formal changes of anchors in (2) can use the transfers of [the coefficient proof §3](WILSON_ISOTROPIC_COEFFICIENTS.md#3-the-triangular-recursion-and-its-rate). In (13) add these with the signs giving the pointwise matching on a regular completion, keeping both ends of each retained transfer. The summed change is zero. The actual remainders in (8)–(9) were assigned at their own anchors. The replacement of the regular leading action by $\mathcal B_{i+1}$ here carries only the bounded factor $\lambda_i(b)$, since $b\mathcal B_{i+1}$ has already been extracted. Its taper has exponential tails. Near marks the local contributions in this comparison are bounded uniformly by the regular moment estimates, bounded prices and the fixed excluded collar. Retain the resulting local differences only out to distance $N$ of marks. All omitted terms and finite-range replacements cost at most $C M(1+b)^k e^{-s' N}$, which gives (14) on increasing $C_*$. The definitions can be made by the same local formulas on the cover for every embedded patch, including using finite caps for the outgoing clamped densities.

This proves the stated compact normalization estimate based on the linked response and transport arguments. Discarding all the terms of (14) and all marked contributions would still cost an error at their actual, possibly very small, suppression exponent. Retaining their spatial dependence is a separate part of the iteration.

