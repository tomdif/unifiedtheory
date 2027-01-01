# Keeping the compact fluctuation integral in the regular recursion

23 December 2026 · Research proof for review · [Local response](WILSON_SYM27_RESPONSE.md) · [Decreasing parameter](WILSON_SYM27_RUNNING_ERROR.md) · [Conditional densities](WILSON_SYM27_LOCAL_SAMPLING.md)

## 1. A partition of the actual Haar integral

Use one free link in the rooted cell gauge, with center $U_h^0$ and $U_h=\exp(X_h)U_h^0$, angle $|X_h|\le\pi$. Put $t=b^{-1/2}$, $X_h=tY_h$ and
$$
 d\ell(Y)=\frac{d^3Y}{(2\pi)^{3/2}},\qquad
 d\Lambda_b(U)=2\pi^2(b/(2\pi))^{3/2}dU,\qquad
 J(X)=(\sin |X|/|X|)^2 ,
$$
where $dU$ is probability Haar. Thus $d\Lambda_b(U)=J(tY)d\ell(Y)$ in the chart. Choose a small fixed $r>0$ and $\chi(X)=e^{-\theta(X)}$ on $|X|<r$, zero outside, with $\theta$ radial convex, zero on $|X|\le r/2$, smooth in the open ball and diverging like $1/(r-|X|)$ at its boundary. For example integrate twice a nonnegative smooth function of the radius which vanishes up to $r/2$ and equals $2/(r-u)^3$ near $u=r$, with zero initial value and slope. Then $\chi$ is smooth also across the sphere. Every fixed derivative of $\theta$ is bounded in the open ball by a fixed polynomial in $1+\theta$.

Partition $d\Lambda_b$ by the factors $\chi$ and $1-\chi$. The latter is a positive measure on physical links, assigning weight only at angles $\ge r/2$. On the first piece use the compact coordinates. Let
$$
   h_b=\int\chi(tY)e^{-|Y|^2/2}d\ell(Y)=1+O(e^{-c b}).
$$
On the second piece one may adjoin an independent dummy vector with law $h_b^{-1}\chi(tY)e^{-|Y|^2/2}d\ell(Y)$. These are exact identities. In particular $h_b$ need not be raised to a large volume and estimated by one. The common Haar and pin powers on all links are the $\mathcal N_b$ of [the excision argument](WILSON_SYM27_EXCISIONS.md#1-the-comparison).

## 2. Estimates on the compact law

Write $\langle\cdot\rangle$ for the measure proportional to
$$
               e^{-\Psi(Y)}\prod_h \chi(tY_h)d\ell(Y_h).              \tag{1}
$$
In this section assume the uniform regular Hessian bounds (2) of [the conditional density comparison](WILSON_SYM27_LOCAL_SAMPLING.md), including upper absolute block row bounds, and $|\partial_h\Psi(0)|\le C$. The singular single-vector terms are outside $\Psi$.

We need the following facts, uniformly in the number of coordinates. They also hold for restrictions to subsets with the other coordinates set to zero.

* The weighted covariance estimate of that comparison holds, with the same choice of exponent from the regular Hessian. One can take a specified exponent whenever the weighted symmetric lower bound used there holds.
* There are uniform $c,C>0$ such that $\langle e^{c|Y_h|^2}\rangle\le C$.
* For every fixed $p<\infty$ and fixed derivative order $l\ge1$,
$$
       \|\partial^l\theta(tY_h)\|_{L^p}\le C_{l,p} e^{-c_{l,p}b},      \tag{2}
$$
where derivatives can be taken in the unscaled argument. The estimates on moments and barriers are for the law with zero or bounded gradient at the origin. We only use the density comparison, which does not require this gradient bound, for arbitrary fixed exterior vectors.

For the second assertion, fix a coordinate $h_0$, use $w_h=\exp(-\nu d(h,h_0))$ with small fixed $\nu$, and integrate $Y_h\cdot\nabla_h$ by parts in the density. The boundary vanishes. The barrier term is nonnegative. The Hessian lower bound after conjugation by $\sqrt w$ gives
$$
 \begin{split}
 \sum_h w_h\dim Y_h
   &\ge\left\langle\sum_h w_h Y_h\cdot\nabla_h\Psi(Y)\right\rangle
    \ge c\sum_h w_h\langle |Y_h|^2\rangle-C\sum_h w_h.
 \end{split}
$$
For the last inequality integrate the Hessian on the segment from 0 and use the gradient bound at 0. Polynomial growth bounds the weight sum. This gives bounded means, and the variance estimate (4) of the density comparison applied after an arbitrary linear tilt gives the centered subgaussian bound for each scalar coordinate. Indeed the second derivative of the log moment generating function is that tilted variance. Integrate twice and use bounded dimension.

For (2), fix the other coordinates temporarily. In $X=tY_h$ the oscillation of the remaining regular potential is $\le C_0 b$ on the ball by the gradient and absolute Hessian rows, even at the largest allowed values of all other coordinates. Compare the conditional integral to the inner ball. On $\theta(X)\ge (2C_0+4)b$ the integral of any fixed polynomial in $1+\theta$ has an exponentially small conditional bound by keeping half of $e^{-\theta}$. On the rest use the polynomial bound in $b$ and the **unconditional** tail $|Y_h|\ge r/(2t)$ for a nonzero derivative. This proves (2). This argument applies to any fixed number of derivatives and moments. A finite set of sites may also use the uniform ball factor instead of $\chi$ for the second-moment upper bound, since the omitted boundary contribution has favorable sign.

## 3. The compact regular recursion

On a regular field take the potential of [the response calculation](WILSON_SYM27_RESPONSE.md#1-setting-and-norms), using uncompressed $U_h=\exp(tY_h)\widehat U_i(V)_h$ on the ball. Use the original classical and correction functions there, with no radial extension of their arguments. For the regular reference use
$$
      \tfrac12Y^T H Y+uR_t,\qquad 0\le u\le1,
$$
where $R_t$ is the Taylor subtraction at each base of [the local remainder argument](WILSON_SYM27_EXACT_STEP.md#2-keeping-the-error-of-a-single-density), including the Haar logarithm. For the input error use $u=1$ and the tilt $\rho\sum_y f_{i,y}(U)$, and allow the auxiliary single density tilt used in the response proof. Multiplication by $\prod\chi$ is used on **all** laws.

For sufficiently small $r$ and large $b$ the bounds in §2 hold. The Taylor terms beyond the pivot change the Hessian by $O(r)+O(t^2)$ in absolute exponential rows. The tilt contributes $O(t^2)$ at rate $1.9 S$ with the strong norm of the response proof. The leading pivot and the choices of covariance exponents there remain available. The compact formulas for response (3) in that proof satisfy all five estimates (4) there. The following details specify the checks needed for this change of law.

* Fixed external derivatives see no barrier. The moment and cumulant estimates, the comparison by cutting at zero and the finite-volume limit use (1), §2 and the same exponential arrays. An additional barrier factor when using integration by parts has all the required moments and first $Y$ derivative moments by (2). Truncation of this factor away from its own site is unnecessary.
* In the mean identity (8) there and every real integration by parts of [the expansion](WILSON_SYM27_REAL_LAPLACE.md#2-a-real-extension-and-moments-independent-of-volume) add the term $t\,\partial_h\theta(tY_h)$ to the derivative of the regular perturbation, without multiplying this term by $u$. Stop the recursion whenever it occurs. Such terms are exponentially small at the anchored indices by (2). Cumulants with external derivatives have the same spatial estimates using the first $Y$ derivative in (2). In particular a divided power of $t$ of any fixed order costs only a change in constants. This also checks the first fluctuation coefficient (4) of [the running comparison](WILSON_SYM27_RUNNING_ERROR.md#31-the-first-fluctuation-coefficient-on-the-tests).
* In the fourth-derivative smoothing argument the transport field for a moving center has size and first $Y$ derivative bounded by $C t^{-1}e^{-c\,d(e,\pi h)}$. Its integration by parts picks up the same first barrier derivative. The transformed compact density in a physical link vanishes to every fixed order at its moving boundary. This justifies the fixed-link calculation for merely continuous fourth derivatives by the hybrid exhaustion argument there. No extra derivative of the incoming density is required.
* The derivatives at fixed displacements and the group argument use only $|X_h|\le r$. The phase domains, margins and the order-independent transported tests can be chosen as before. The constants involving the barrier can depend on $r$ after the group has been chosen.

There is one additional term in the fresh density. The negative log of the Gaussian **with the compact factors** is given by integrating along $H_v=I+v(H-I)$, starting at $I$. With $d_h=3$ per free link this is
$$
          -\sum_h\log h_b+
               \frac12\int_0^1\sum_{j,l}
                    (H-I)_{jl}\langle Y_jY_l\rangle_{v}\,dv .         \tag{3}
$$
Here $j,l$ are scalar slots. Use the first slot as anchor. For $G_v=H_v^{-1}$ the exact identity is
$$
   \langle Y_jY_l\rangle_v=(G_v)_{jl}
         -\sum_p(G_v)_{jp}\langle t\partial_p\theta(tY)\,Y_l\rangle_v .\tag{4}
$$
With the first term in (4) the integral is the diagonal log formula for $\tfrac12\log\det H$, since $H-I$ and $G_v$ commute. The remaining terms including $-\log h_b$ have anchored $J$ norm $O_P(b^{-P})$ for every fixed $P$. For the covariance part first use the exponential rows of $H-I,G_v$ and their differentiated inverse formulas. At large external radius, either an array travels a fixed fraction of that radius or the finitely many score factors can be split as in §2 of the local remainder proof. The factor of (2) and its $Y$ derivative occur at the specified $p$ and have exponentially small moments. This gives the ordinary spatial estimates with the additional small factor. Uniform exponential rows of $G_v$ follow from the common gap along the segment. These rates can be chosen before shrinking $r$.

Consequently take the difference between (3) and the diagonal log formula **inside the fresh error**, along with the Taylor remainder for the $R_t$ integral computed in (1). This is an exact change in the definition of $r_{i,x}$ in (5) of [the local step](WILSON_SYM27_EXACT_STEP.md#3-matching-and-defining-the-recursion). Keep the same formal coefficients, $b_+$ and $c_i(b)$. With the new $K$, $f_i$ and $d_i^{\rm rem}$ the proof of [the decreasing-parameter estimate](WILSON_SYM27_RUNNING_ERROR.md) then gives
$$
                      J(f_i)+|d_i^{\rm rem}|\le C_P b_i^{1-P}         \tag{5}
$$
down to a fixed large threshold for sufficiently high fixed $P$. All uses here of the stationary and perturbative estimates are conditional on the analytic arguments in the linked notes. Importantly the compact tail in (3) has been kept, even when multiplied by an exponentially large number of sites.

## 4. A reference with a specified output mask

We next describe explicitly a finite calculation of the normalizing error near a rough output. Fix an accuracy parameter $D>0$ and $b=b_i$, put $N=\lceil C_D b\rceil$ with the coefficient chosen sufficiently large, and require the shortest output period to exceed a sufficiently large multiple of $N$. Constants in exponents can be adjusted by increasing $C_D$. The prescribed state has $I_{i+1}(V,\Gamma')=1$ in the notation of [the test](WILSON_SYM27_QUIET_TEST.md). Only its upper amplitude consequence outside the boxes is needed, including the relaxed bound in free patches.

Use finite-range approximations to the ordinary $a_i$, the extension of $D_i$, and the center $\bar U=T_i^{[N]}(V)$ as in §2 of the test. For actions take charged word tails with all needed derivatives bounded by $C e^{-cN}$ per base, including exponential rows at a smaller exponent. The marked tapers of $\mathcal B$ may be cut at $N$ in their current units at this accuracy. Write $D^N$ for the input correction so obtained, and $A^N=\sum a_i^N$ for the ordinary input. For $f^\#$ use the largest allowed clamped cube as in [the local step, §4](WILSON_SYM27_EXACT_STEP.md#4-a-choice-of-extension-on-rough-links), capped at $N$ in fine units. This changes values by $O(e^{-c N})$ even on arbitrary fields. The two clamped arguments agree on the smaller cube and obey the regularity margin. It makes no assertion about changes of a discontinuous decision when links are perturbed. All approximations involving such decisions are made **at the same physical links**.

Let $O$ be the set of cells outside a sufficiently large fixed collar of $\Gamma'$. Use the independent free vectors at all sites. In $U^O$ use $\exp(tY_h)\bar U_h$ on $O$ and $\bar U_h$ elsewhere. Define $F_O$ by varying $A^N+\alpha W^{\rm ord}$ on $O$ from zero displacement and subtracting both its constant and its linear terms in $X_O$. Omit pins whose stencils are disjoint from $O$, so only regular pin stencils occur. Set
$$
 \begin{split}
  \Psi_O(Y)={}& b F_O(tY_O)+ D^N(U^O)-D^N(\bar U)
                    -\sum_{h\in O}\log J(tY_h)\\
       &+F_f^O(Y)+\tfrac12\sum_{h\notin O}|Y_h|^2,\qquad
    Z_O=\int e^{-\Psi_O}\prod_h\chi(tY_h)d\ell(Y_h).                  \tag{6}
 \end{split}
$$
The convention $h\in O$ means $\pi h\in O$. For $F_f^O$ discard input bases in a fixed enlargement of the excluded cells. Elsewhere use the same clamped densities evaluated on $U^O$ with radii **fixed independently of $Y$**, a small fixed fraction of the distance to excluded cells, rounded down and capped at $N$. If there are no excluded cells use $N$ everywhere. These cubes stay inside the regular domain by the collar bound (5) of [the cut proof](WILSON_SYM27_EXCISIONS.md#2-room-between-the-thresholds). Use the same $d_0$ and margins as for the actual $\#$ extension. We can place a further fixed collar of retained quiet cells between the point where the radius first becomes positive and the holes.

The Hessian bound on $F_O$ at zero follows by the localized pivot comparison of [§3 of the cut proof](WILSON_SYM27_EXCISIONS.md#3-the-regular-coefficients-on-a-perforated-region). The approximations change it by $O(e^{-cN})$ in row sums on active slots, by the regularity of the pin stencils there. All the estimates of §§2–3 hold for this restricted law, with a possibly smaller positive rate independent of $N$. The proof for the tilt needs only the weak exponential bounds at the smaller rate, since it is now a collection of fixed clamped evaluations. Clamping shortens distances to the base and repeated links are counted by the sum of the original slots. The estimates also hold for convex combinations with the identity quadratic and with other restrictions having the same lower and row bounds. Every varying term in (6) reads only a distance $C N$ in the variables and the data. For a finite component one can construct the law on a neighborhood by freezing the exterior vectors at zero and omitting additive constants.

## 5. Where the discrepancy of (6) lives

Put $b_+=b+\lambda_i(b)$ and use the same exact or exponentially accurate extensions throughout. Define
$$
 \begin{split}
 E_{\rm norm}={}&D^N(\bar U)-\log Z_O\\
 &-\left[M(c_i+d_i^{\rm rem})+\lambda_i(b)\mathcal B_{i+1}(V,\Gamma')
        +D_{i+1}^{\rm ext}(V;b_+)+\sum_x f_{i+1,x}^\#(V)\right].
                                                                    \tag{7}
 \end{split}
$$
$M$ is the number of coarse cells. There are functions $e_x$ reading data, including marks, only within $C N$ of $x$, zero outside $B_{C N}(\Gamma')$, such that
$$
       \left|E_{\rm norm}-\sum_x e_x\right|\le M e^{-D b},
       \qquad
       |e_x|\le C e^{-c\,d(x,\Gamma')}\quad (e_x\ne0).                 \tag{8}
$$
The leading constant in the second bound is independent of $N$. This strengthens the total cost bound needed in the earlier excision argument.

Here are details of a local construction. Compute the negative log integral in (6) in three stages. Use (3) with the actual restricted pivot and the identity on the excluded cells, then integrate the regular remainder with parameter $u$, then the tilt $F_f^O$ with parameter $\rho$. Each expectation has a distinguished anchor in its defining sum. The anchored nonconstant terms and their gradients have uniformly bounded moments with exponential tails in their varying indices. In particular subtract the classical constant and linear terms at every base and the quadratic term used in the pivot, so $b$ times the Taylor difference on the small tube has these bounds with no large coefficient. The correction uses its constant subtraction, while the tilt contains its constant. The gradient of the full regular potential at zero is $O(t)$ per slot. Compare at each anchor to the same formulas with only a ball of radius $N$ about it active and everything else fixed at zero. The change is $O(e^{-cN})$ by the interpolation with a decoupled complement in [§2.3 of the response proof](WILSON_SYM27_RESPONSE.md#23-infinite-volume-interpretation). To see this directly, a change in a gradient on either side of a cut is bounded in $L^2$ by $C e^{-c d}$ at distance $d$ from the other side, by the mixed Hessian rows and moments. In the covariance estimate with the anchored term give the gradient of the change the weight $e^{-\nu d(\cdot,x)}$. The product of its weighted norm with the oppositely weighted anchored norm is exponentially small, allowing moment tails of the test itself. Single-site barriers cancel in the interpolation. The decoupled test can then be restricted to the ball at the same accuracy. The formulas thus obtained, including the outside data read by the ball, have range $C N$.

Before taking differences at individual bases in (7), add the signed transfers for the coefficient matching (6) of [the local remainder proof](WILSON_SYM27_EXACT_STEP.md#3-matching-and-defining-the-recursion), choosing signs to give equality on the regular cover. Use the exponentially localized clipped extensions of [§4 of the fixed-order recursion](WILSON_SYM27_FINITE_ORDER.md#4-anchors-and-repeated-transport), with both ends of each retained transfer evaluated by the same rule. The net sum vanishes. Truncating at range $N$ costs $O(e^{-cN})$ per base. The real remainder, including the discrepancy of (3)–(4), and the $f$ response were assigned at their own bases, so require no formal transfer.

At a base $x$ use a regular completion on a cube of radius proportional to $\min(N,d(x,\Gamma'))$ if this radius exceeds the fixed collars. The actual and completed formulas on a smaller cube agree up to $C e^{-c\min(N,d(x,\Gamma'))}$ in moments, with the same bound on gradient differences of their regular potentials at still smaller radii. This is the argument of [§6 of the local step](WILSON_SYM27_EXACT_STEP.md#6-exact-normalization-up-to-a-boundary-charge), now with the exact compact Gaussian formula. In particular (i) subtract the linear terms even on the perforated law before comparing, (ii) use consecutive clamps for the values and first derivatives of the incoming tilt, (iii) compare on a common smaller ball by interpolating the two potentials with the same barriers. The bounded-moment estimates, (4) of the conditional density argument and the exponential coefficient tails prove the assertion. The values of the two outgoing extensions use the same boundaries for their clamping estimates. Near excluded cells all the anchored terms are bounded by constants, including the missing terms where the pivot is the identity. The difference of the $\lambda_i$ terms on switching to the full blended action has the same taper bound since $\lambda_i$ is bounded.

It follows that the sum of the locally evaluated discrepancies agrees with (7) up to $C M e^{-cN}$, and each discrepancy is $O(e^{-c\min(N,d(x,\Gamma'))})$. Discard those farther than $N$ from the marks, increasing $C_D$ to prove (8). On an empty mask the remaining sum is zero. On several separated sets of output marks the retained terms split as soon as their data neighborhoods are disjoint. This localization is for scalar values. It requires no derivative of a rough-field decision.

The compact law (6) has a uniform relative marginal comparison even in the presence of the excluded cells. The other part of the calculation is to bound the insertion which changes this reference into the actual marked integral. That step still requires the action reserve and control of the number of changed normalizing factors.
