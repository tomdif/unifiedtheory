# Revealing a Wilson band one layer at a time

29 December 2026 · Finite lattice argument for review · [Wilson interpolation](external/yang_mills/WilsonBrownianBridgeAndSpatialSweep.txt) · [Prior one-step identity](WILSON_BRIDGE_ENTROPY.md) · [Boundary test](WILSON_TWO_BOUNDARY_ALTERNATIVES.md) · [Checks](scripts/wilson_band_information_checks.py) · [Scalar Lean steps](UnifiedTheory/Audit/WilsonBandInformationBounds.lean)

## 1. What the estimate controls

Use the ordinary four-dimensional periodic $SU(2)$ Wilson measure with weight $\exp(\beta\sum_p\frac12\operatorname{Tr}U_p)$, $\beta>0$. Give each link the metric of the unit quaternion sphere. Write
$$
       \mathcal E_P(F)=\mathbb E_P\sum_e|\nabla_e F|^2 .
$$
Spatial periods are at least three. Center two closed bands at times $0,j/2$ of an even clock $j$. At half-width $n$ read all spatial slices inside them and all links joining consecutive slices inside them. Take $0\le n\le k$ with $4k<j$, $k\ge1$.

Compare two laws $P_+,P_-$ of these bands.

* For $+$, take one periodic field and multiply the spatial links of the second band by an independent uniform choice of the eight spatial center flips, the same flip throughout the band.
* For $-$, take the bands on two independent periodic fields with the same parameters.

A flip multiplies links through each selected spatial seam by $-1$. On the whole ring it preserves the action. Using it on one record forgets the relative center orientation. One can also omit it and use complete records throughout.

Put $P=(P_++P_-)/2$ and give the true hypothesis $H=\pm1$ equal prior probabilities. With $\mathcal A_n$ the observed bands put
$$
       M_n=\mathbb E[H\mid\mathcal A_n],\qquad
       V_n=\mathbb E M_n^2,\qquad
       \delta_n=\|P_+|_{\mathcal A_n}-P_-|_{\mathcal A_n}\|_{\rm TV}.
$$
Thus $V_n$ is half the integral of the squared density difference divided by the sum, and
$$
                    V_n\le\delta_n=\mathbb E|M_n|\le\sqrt{V_n}.
$$
At $n=0$, $\delta_0$ is exactly the [quotient-cut test](WILSON_QUOTIENT_OVERLAP.md#1-the-criterion). Independent vertex gauge actions and separate center flips preserve each law, so passing to orbits preserves variation.

Suppose $C>0$ and
$$
 \tfrac12(\operatorname{Var}_{+} F+\operatorname{Var}_{-} F)
                 \le C\mathcal E_P(F)+\epsilon\qquad (|F|\le1).    \tag{1}
$$
Only the explicit real invariant tests in §4 are needed. Their gradients are on the actual links of the displayed bands. A sufficient condition is the weak variance inequality with coefficient $C$ and error $2\epsilon/3$ on a single **ordinary unconditioned** periodic Wilson lattice. Indeed the tests are invariant under separate band flips, and for the product case variance tensorization pays twice the error with unchanged coefficient. It suffices to allow bounded invariant tests supported on the two bands, including sections with one band fixed.

Set
$$
  c_*=\frac{3\sqrt3}{\pi},\qquad K=\sqrt{c_*\beta C},\qquad
                       T=k\log(1+1/K).
$$
For zero error the conclusion is
$$
 \boxed{\displaystyle
     \frac{V_0}{1-V_0}\ \le\
              \frac{V_k}{1-V_k}\operatorname{sech}^2 T .}           \tag{2}
$$
The finite Wilson densities are strictly positive. For $\epsilon\ge0$ one has
$$
    (V_0-2\epsilon)_+(1-V_k-2\epsilon)_+\sinh^2 T
                                       \le V_k-V_0.                \tag{3}
$$
There is no factor counting spatial links. The odds at the shorter remaining separation matter. No uniform $C$ or uniform bound on these odds is assumed proved. Section 5 gives a pressure estimate and [the boundary test](WILSON_TWO_BOUNDARY_ALTERNATIVES.md) removes the odds by changing the variance to be tested.

## 2. Continuous reveal inside a time step

One can also grow a single closed band, starting at any width, to predict a bounded random vector measured on the strictly unobserved exterior beyond the final band. We may condition on information from that exterior, leaving the Wilson factors at the revealed layers unchanged. In this version $M$ is the posterior mean of the target, optionally centered by subtracting the mean before observing any band, and $V$ its squared $L^2$ norm.

At step $n$ consider each outward front, inverting backward temporal links. Let $X_i$ be a spatial link at the old front, $Y_i$ its counterpart on the new slice and $D_x$ the outgoing temporal link at site $x$. For $i=(x,z)$ put $R_i=D_xY_iD_z^{-1}$. The crossing factor is exactly
$$
   \prod_i e^{\beta X_i\cdot R_i}
       =\text{constant}\prod_i G_1(X_i,R_i),\qquad
   G_s(a,b)=(\beta/(2\pi s))^2 e^{-\beta|a-b|^2/(2s)}.
$$
All new slices are distinct, including when two fronts start from the same slice. Expose the $D$'s first. They have independent Haar law even given the past and hypothesis, by vertex gauge changes at the new sites, also acting on the next outgoing links. Those changes do not affect a disjoint target or pin. Hence $M$ has no increment at this exposure. The center flip in §1 preserves the crossing factor and spatial potentials.

Between the two ends insert independent four-dimensional Euclidean Brownian bridges with variance rate $1/\beta$ per coordinate, one for each spatial link on each front. At fraction $0<u<1$ the single-time law is
$$
           Z_i=(1-u)X_i+uR_i+\sqrt{u(1-u)/\beta}\,\xi_i,            \tag{4}
$$
with independent standard four-vectors $\xi_i$. Expose the bridges from the old ends. At $t=n+u$ the posterior mean is a function $m_t(Z)$ of the new Euclidean fronts alone, with any exterior conditioning parameters held fixed. Indeed the bridge denominator $G_1$ cancels the crossing factor. Only $\prod_i G_{1-u}(Z_i,R_i)$ and the future weights remain in the posterior ratio. All other observed factors cancel. For the product hypothesis the two future regions are integrated separately. The hypothesis-dependent normalizations must be retained.

Changing frames on the new sites eliminates the $D$'s from this ratio. The ratio is invariant under independent vertex rotations on each Euclidean front. Rotate $Z$ and change variables in $R$ and the next outgoing links, leaving the far sites alone. Even with just one step between two new boundaries, one changes the two ends of the joining link separately. In the flipped experiment a separate center flip of an entire band permutes the uniform choices for $+$ and preserves the $-$ law. Equivariance of (4) therefore gives the invariances of the averaged tests.

The interpolation identity is
$$
                V_{n+1}-V_n
        =\frac1\beta\int_0^1\mathbb E|\nabla_Z m_{n+u}|^2\,du.       \tag{5}
$$
Condition first on the past and $D$. The density of an intermediate point is proportional to the incoming free heat kernel times the positive future integral $h$. The numerator $a$ and denominator $h$ of $m=a/h$ solve the backward heat equation in the front coordinates. Applying $\partial_u+\Delta/(2\beta)$ to $|a|^2/h$ gives $h|\nabla m|^2/\beta$. Integration against the incoming kernel gives (5) by parts. This computation is componentwise. On compact subintervals the bounded endpoints give Gaussian tails and bounded ratios and derivatives. At $u=0$ continuity gives $M_n$. At $u=1$ the bridge ends determine the new slice given $D$. The past bridge adds no further information once both physical ends are known. Thus martingale convergence gives $M_{n+1}$ in $L^2$. This argument also applies with a fixed disjoint boundary by disintegration of the positive path integral.

## 3. Putting the gradients on the original links

Use the weight $w(u)=c_*/(1+12b(u)^2)$, $b(u)=\min(u,1-u)$. It has integral one by $\arctan\sqrt3=\pi/3$. Average out the bridges **at their true physical endpoints**, setting
$$
   B_n=\int_0^1 w(u)\,\mathbb E_\xi m_{n+u}(Z)\,du,\qquad
   F=\sum_{n=0}^{k-1}p_n B_n
$$
with real $p_n$. Then
$$
          \boxed{\displaystyle
       \mathcal E_P(F)\le c_*\beta\sum_n p_n^2(V_{n+1}-V_n).}       \tag{6}
$$

Here are the details of the pullback. For one fractional step denote the gradient after Gaussian averaging, with respect to the mean of $Z_i$, by $g_i$. All estimates may be summed over output components. Spatial gradients at the two ends have lengths at most $(1-u)|g_i|$ and $u|g_i|$. At each actual spatial link the incident coefficients sum to at most one after integration in $du$, counting a shared initial slice twice. For a temporal link at $x$, differentiating $R$ gives at most $u\sum_{i\ni x}|g_i|$. There is also a bound $(1-u)\sum_{i\ni x}|g_i|$. Indeed the Gaussian average is invariant under a vertex rotation of the mean in (4). The variation of the $uR$ part under that rotation is exactly the variation from left multiplying $D_x$. It is canceled by the variation of the $(1-u)X$ part. This argument uses independent front invariance before pulling back a shared slice. A unit quaternion tangent induces a velocity of length one on each incident unit link. Squaring and summing uses six incidences per vertex and two ends per spatial link. Each temporal link belongs to only one step. Cauchy in $u$ therefore bounds its contribution after summation by
$$
          \sum_n p_n^2\left(12\int_0^1 b^2 w^2\,du\right)
                                     \int_0^1\sum_i |g_i|^2\,du .
$$
For the spatial term use the same integrated coefficient. For each fixed physical field write $a_n(u)=(\sum_i|g_i|^2)^{1/2}$. Apply Cauchy with the *integrated* coefficients at each link:
$$
 \sum_{\rm spatial}|\nabla_e F|^2
      \le \left(\int_0^1 w^2\,du\right)
                       \sum_n p_n^2\int_0^1 a_n(u)^2\,du .
$$
Indeed take the first squared factor at each link to be the integral of the incident coefficients times $w^2$, and put $p_n g_i$ in the second, still with the incident coefficients. The first factor is at most $\int w^2$ by the symmetry of $w$.

Now $\int (1+12b^2)w^2=c_*$. By Jensen $\sum_i|g_i|^2\le\mathbb E_\xi|\nabla_Zm|^2$. Taking expectations and using (5) proves (6). One can first truncate all integrals to $[\eta,1-\eta]$. The same bounds for the tails give convergence of the gradients in $L^2$ by (5). The variance inequalities on smooth bounded tests pass to the stated tests by this approximation.

## 4. The variance retained under averaging

Write $d_n=V_{n+1}-V_n$. For the binary experiment define $\theta_n\in[0,1]$ by
$$
      \theta_n d_n=\int_0^1 w(u)(V_{n+u}-V_n)\,du .
$$
Take $\theta_n=0$ if $d_n=0$. In the mixed law the orthogonal increments are $M_0$, $M_{n+1}-M_n$ and $H-M_k$, of squared norms $V_0,d_n,1-V_k$. The projection coefficients of $B_n$ on these directions are one on the initial mean and on earlier increments, $\theta_n$ on the current increment and zero on later increments and the last residual. For example
$$
           \mathbb E[B_n M_{n+1}]=\mathbb E[B_n H]
                         =\int_0^1 w(u)V_{n+u}\,du .
$$
This uses independence of the inserted bridge given its physical ends, followed by the martingale identity. A zero-norm direction can be ignored.

Choose a decreasing profile $f_0,\ldots,f_k$ and $p_n=f_n-f_{n+1}$. Put $g_n=f_{n+1}+\theta_n p_n$. Since $\mathbb E F=0$,
$$
 \tfrac12(\operatorname{Var}_{+}F+\operatorname{Var}_{-}F)
       =\min_{z\in\mathbb R}\mathbb E(F-zH)^2
       \ \ge\ \min_{y\in\mathbb R}
      \left[A(f_0-y)^2+\sum_n d_n(g_n-y)^2+B(f_k-y)^2\right],      \tag{7}
$$
where $A=V_0,\ B=1-V_k$. The shift of the free constant absorbs $f_k$. The weights sum to one.

Use $\lambda=\log(1+1/K)$ and $f_n=\sinh(\lambda(r-n))$. By continuity choose $0\le r\le k$ so that the weighted mean in (7) is zero. For every $g_n$ between $f_{n+1}$ and $f_n$,
$$
                        Kp_n\le\sqrt{1+g_n^2}.                    \tag{8}
$$
On an interval on one side of zero, bound the difference of the two hyperbolic sines by $(e^\lambda-1)$ times the smaller endpoint hyperbolic cosine, using $|\sinh x|\le\cosh x$. Across zero the difference is at most $\sinh\lambda\le e^\lambda-1$. This proves (8).

Inequality (1) is applied to $F/(f_0-f_k)$, which has absolute value at most one. Combining (6)–(8) cancels the interior squared terms. With $x=\lambda r$ and $D=1-A-B$ this gives
$$
    A\sinh^2 x+B\sinh^2(T-x)
         \le D+\epsilon\,[\sinh x+\sinh(T-x)]^2 .                   \tag{9}
$$
For zero error the minimum on the left is
$$
            \tfrac12\left(\sqrt{(A+B)^2+4AB\sinh^2 T}-(A+B)\right)
$$
by expanding double angles, or minimizing in $e^{2x}$. Hence $AB\sinh^2 T\le D(D+A+B)=D$, equivalent to (2). With error, subtract $2\epsilon$ from each weight and use the same minimum when both new weights are positive. This gives (3).

## 5. A quantitative input and a limitation

Let $z(g)$ be the ordinary Wilson trace in Perron units on these spatial sides and $g=j/2-2k$. By the [separated-interval estimate](WILSON_SEPARATED_RING_INFORMATION.md#1-a-product-upper-measure) and data processing for the independent flip,
$$
    D_{\rm KL}(P_+|_{\mathcal A_k}\Vert P_-|_{\mathcal A_k})
                       \le B_k=2\log z(g)-\log z(j).
$$
Writing $p,q$ for the two densities, the affinity is at least $e^{-B_k/2}$ by Jensen. Its square is at most $\int 2pq/(p+q)=1-V_k$ by Cauchy. Thus for zero error
$$
                 \delta_0^2\le V_0\le
                 \frac{e^{B_k}-1}{e^{B_k}-1+\cosh^2 T}.             \tag{10}
$$
For example $\cosh^2 T\ge1023(e^{B_k}-1)$ suffices for $\delta_0\le1/32$. One may substitute any upper bound on the actual shorter-separation odds directly in (2). For weak variance use (3) with a positive lower bound on $1-V_k-2\epsilon$. Near-perfect distinguishability can consume the gain, even for a strong bound on the decay of the odds.

Nothing here proves either variance input on a refining physical family. The comparison is made at the same bare coefficient on all copies, and changes neither the Wilson action nor the spatial volume.

