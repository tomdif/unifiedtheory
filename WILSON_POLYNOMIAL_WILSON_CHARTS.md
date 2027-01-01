# Open Coulomb charts through every fixed polynomial distance

29 December 2026 · Proposed proof for review · [Weak comparison](WILSON_JOINT_WEAK_ESTIMATE.md) · [Price](WILSON_ALL_ORDER_FACE_PRICE.md)

## 1. Claim

Take a periodic Gibbs state on $\mathbb Z^4$ for the isotropic $SU(2)$ Wilson action, $B=\sqrt b$, $g=1/B$. We use [periodic reflection positivity](WILSON_PERIODIC_MIRRORS.md#1-claim-and-scope) for coordinate and diagonal mirrors, including translation invariance. Fix **any** $K\ge1$ and any fixed $C$. On open cubes of side $2\le L\le C B^K$ we claim a rooted Coulomb chart with scaled link logs $a$ satisfying, for every fixed $\epsilon>0$,
$$
           \|a\|_\infty+\|T^*a\|_\infty\le B^\epsilon                \tag{1}
$$
outside events of probability smaller than every inverse power of $B$. Here $T=d^*\Delta_2^{-1}$ on the cube. For $r=2^t$ with a fixed sufficiently large multiple of $r$ in margin around a face of the cube we also claim
$$
              \|r^2(d M_t a)_f\|_p\le C_{K,C,p}                     \tag{2}
$$
for all fixed moments, with the usual small-chart cutoffs. The constants are uniform in position, coupling sufficiently large and periodic state. There is no uniformity assertion in $K$ or for exponentially large $L$.

## 2. Oscillation on a rough chart

Choose $\omega=1/10$, $\xi=1/256$, $D_0=6(K+2)$ and take the order $N$ of [the weak comparison](WILSON_JOINT_WEAK_ESTIMATE.md#1-parameters-and-claim) with length exponent $K+1$. Assume the chart hypotheses there on a large multiple of $H_*=2^{T_*}\le C B^{K+1}$. Write $A_0\le B^\omega$ for a bound on both sup norms on the main event, with all cutoff transitions negligible. For translates $f,f'$ of the same orientation at distance $O(r)$, $r=2^t\le H_*$, take in one color
$$
                  Z(x)=r^2((d M_t x)_f-(d M_t x)_{f'}).
$$
All stencils have fixed room. We have
$$
                \|Z(a)\|_p\le C_p(1+A_0(r/H_*)^3).                 \tag{3}
$$

For the proof use [the filter estimates for oscillation](WILSON_SMOOTHED_OSCILLATION.md#2-coefficient-estimates). At $u=2^s$ they give
$$
 \begin{aligned}
 \int_0^{T_*} Z\dot C_s Z^*\,ds&\le C,\qquad
 \|Z\dot C_s\|_1\le C D(u,r),\qquad D(u,r)=\min(u^4/r,r^2 u),\\
 \int_0^{T_*} D(u,r)u^{-3}\,ds&\le C,\qquad
                   |Z(M_{T_*}a)|\le C A_0 (r/H_*)^3
 \end{aligned}
$$
on the main event for the last estimate. These use only compact stencils and the primitive in the last bound. For even $p\ge2$ let $U=\sup_{s\le T_*}\|Z(Y_s)\|_p$, finite by the chart and bridge bounds with cutoff. Use cutoff-weighted moments or any bounded extension of the main chart with polynomial size and negligible complement. Applying [the joint identity](WILSON_JOINT_FUTURE_EQUATION.md#1-the-identity) to the real power $Z^p$ gives
$$
 \begin{aligned}
  \partial_s\mathbb E Z(Y_s)^p
       ={}&-\tfrac12p(p-1)(Z\dot C_s Z^*)\mathbb E Z(Y_s)^{p-2}\\
          &+p\,\mathbb J[ Z(Y_s)^{p-1}Z\dot C_s F^{\rm ex}_x]
                  + O(B^{-\infty}).
 \end{aligned}
$$
All expectations here with no ghost slots are ordinary ones since the normalized odd functional gives one on constants. The last force term is bounded using both estimates (1) in the weak comparison by
$$
                 C_p U^{p-1}D(u,r)(B^{-\chi}u^{-3}+B^{-D_0})
$$
up to negligible errors. Its integral is $O_p(1)$ times $U^{p-1}$, since $D(u,r)\le H_*^3$ and $D_0>3(K+1)$. The real bridge term at $T_*$ has bounded moments by the first filter estimate. Integration backwards therefore gives
$$
 U^p\le C_p\big((1+A_0(r/H_*)^3)^p+U^{p-2}+U^{p-1}+1\big).
$$
Division when $U\ge1+A_0(r/H_*)^3$ proves (3) for each such $p$ and hence for all fixed moments. The exponent in the main event was independent of $p$.

## 3. Induction in the exponent

Denote (1) at all sides through $C B^\alpha$ for every fixed $C$ and every $\epsilon>0$ by $P(\alpha)$. The [fixed-size proof](WILSON_EXTENDING_THE_CHARTS.md#1-statement-and-initial-size) gives $P(0)$ from the one-plaquette exponential estimate and the bounded-box Coulomb equation. Assume $P(\alpha)$ with $\alpha<K$, and put
$$
              L_0=B^{\alpha+\xi},\qquad H_*=B^{\alpha+5\xi}.
$$
Use a working cube of a sufficiently large fixed multiple of $H_*$. Its length exponent is at most $K+1$. The number of insertions and the stencils required in §2 are fixed once $K$ is chosen.

Apply [the coarse joining estimate (6)](WILSON_COARSE_FRAMES.md#4-consequence) with local length $\max(8,\lfloor B^\alpha\rfloor)$, unscaled local sup bound $gB^{\xi/4}$ and $O(B^{5\xi})$ coarse centers per axis. The local hypotheses hold jointly by $P(\alpha)$ and a polynomial union bound. The smallness condition follows from $10\xi+\xi/4<1$. The scaled log and canonical primitive sup norms in the working cube sum to at most $A_0=B^{11\xi}$ off negligible events. Since $11\xi<\omega/2$, [the chart derivative and cutoffs](WILSON_LARGE_FRAME_DERIVATIVE.md#3-raw-derivatives-on-the-large-chart) are valid with bound $B^\omega$. This verifies all assumptions of §2 independently of the conclusion at $\alpha+\xi$.

For $1\le r\le C_1 L_0$ form six scaled curls averaged over the four incident faces as in [the Gram estimate (3)](WILSON_COLOR_GRAM_REFLECTION.md#3-a-wilson-reading-with-the-required-symmetry), each six-vector in its own cube about a vertex. Include the reflected centers specified there and take all required room in the interior of the working section. The [restriction result](WILSON_SMOOTH_CURL_COMPARISON.md#3-obtaining-all-smaller-charts-from-a-large-chart) supplies these local sections with both sup norms bounded by $B^{12\xi}$ on the same main event. Use their own symmetry-preserving cutoffs at $B^{\omega/2}$, valid since $12\xi<\omega/2$. Each reading is then a function of the links of its own cube by rooted uniqueness, as required for the reflection test.

By [the change of smoothed curls (1)](WILSON_SMOOTH_CURL_COMPARISON.md#1-estimate) each such vector agrees with its working-section version up to one common rotation and an error $O_p(B^{-1+24\xi})$. Use the transition at the central vertex for all incident bases, by the same gradient bound. For displacements to the reflected centers (3) costs at most a fixed constant since
$$
                  A_0(r/H_*)^3\le C B^{11\xi-12\xi}.
$$
Thus all the alignment errors in [the rank-three inequality (2)](WILSON_COLOR_GRAM_REFLECTION.md#2-an-oscillation-inequality) have bounded moments. That inequality gives bounded moments of the six-vector itself. Transfer back to the working frame and remove the averages by (3) for bounded shifts. This proves (2) for the working chart throughout the required interior.

For each target cube of side at most $C L_0$ use (2) on its enlarged collar through the next dyadic radius. For any fixed $\eta>0$ all the normalized curls needed are at most $B^\eta$ off negligible events, by taking arbitrarily high fixed moments and a polynomial union bound. Choose $\eta<\min(1/4,\epsilon/2)$. The [primitive recovery estimate (2)](WILSON_RECOVERING_PRIMITIVES.md#1-statement) gives a rooted chart on the target cube with joint cost at most
$$
         C(\log(2B))^6(B^\eta+B^{-1+22\xi})\le B^\epsilon .
$$
Its smallness hypotheses follow from these same powers. This proves $P(\alpha+\xi)$. The change-of-frame estimate gives (2) in the target chart at the indicated margins, using arbitrarily small exponents for (1) there. All choices of sufficiently small nested cutoffs agree off negligible events. This completes the step.

At most $\lceil K/\xi\rceil$ steps prove (1) and (2) through the required sides. The product of finitely many constants, and the choice of the lower threshold for $B$, may depend on the final power. The role of reflection here was to control oscillations of **local** observables. No decay of a time transfer operator at physical resolution is inferred in this induction.

