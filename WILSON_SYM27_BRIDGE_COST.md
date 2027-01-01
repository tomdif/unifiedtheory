# The cost of joining time circles at fixed terminal side

23 December 2026 · Research proof for review · [Original switch](WILSON_SYM27_SWITCH.md) · [Fixed spatial cylinder](WILSON_SYM27_FIXED_CYLINDER.md) · [Finite checks](scripts/wilson_sym27_switch.py)

## 1. Result

Assume the Wilson comparison (2) of [the cylinder calculation](WILSON_SYM27_CYLINDER.md#1-why-the-remaining-error-matters) with the extension to fixed spatial side, and the action estimates of [§2 of the switch calculation](WILSON_SYM27_SWITCH.md#2-estimates-on-the-terminal-action). Use the notation there. For a sufficiently large constant $C_*$ take
$$
 m_0\le m\le b^{1/32},\quad n=2^k m,\qquad
 T=\lceil\exp(C_*m^2\sqrt b)\rceil,\qquad s=2^k T .
$$
Then, uniformly through the allowed running depths,
$$
   \boxed{\displaystyle
        \log\frac{Z_B(n,n,n,s)^2}{Z_B(n,n,n,2s)}=o(1),\qquad
                    \gamma_B(n)\ge(2^k T)^{-1}.}                      \tag{1}
$$
The limit is $b\to\infty$. The coefficient of $m^2\sqrt b$ is not optimized. In particular the proof gives the scale $\exp(-C_m\sqrt b)$ for a **lower** bound on $2^k\gamma_B(2^k m)$ at any fixed sufficiently large $m$. It concerns all electric sectors. The original switch at polylogarithmic sides used an arbitrary additional power $b^\eta$ in the logarithm of the clock.

There are two changes to that proof. The new bridge distributes the cost of adjusting almost commuting holonomies over time. We also compare integrals using the kinetic energy of the existing links, allowing free gauge frames except on the test strip. This removes a logarithmic factor in the entropy price.

## 2. Preliminary estimates

Use the time-local bounds (2), (3) of the switch proof, still valid by the strong norm in the fixed-side extension. Take $\ell=\lceil A\log b\rceil$ with $A$ large enough for all the fixed exponents in those estimates, including after taking a third of the interval or shifting it by a bounded number of steps. The bound $m\le b^{1/32}$ allows for all polynomial factors occurring with those tails.

The repair of runs in §4 of the switch proof remains valid with the original repair length $L=\lceil\sqrt b\rceil$. To check the polynomial factors, the pointwise error of the approximating flat spatial field in §3 there is bounded by
$$
                       C(m^2 u+m\sqrt u),                            \tag{2}
$$
where $u$ bounds the spatial plaquette chords. Indeed $C m^2$ swaps suffice for every path, the winding commutator chord is at most $m^2 u$ by the rectangle, and the projection onto a common axis costs $C m\sqrt u$. The original seam interpolation of winding angles has squared chord sum at most $C m^2/L$ over the changing slices. For a run of $d$ slabs, the new cost in that repair including guards and cap perturbations, before correction and entropy, is bounded by
$$
 C b\left[m^3(m^4 b^{-1/3}+m^2 b^{-1/6})+
          m^2/L+b^{-1/3}+m^3(d+1)L b^{-20}+m^3 e^{-a'\ell}\right].
$$
The first two powers are at most $b^{2/3+7/32}$ and $b^{5/6+5/32}$ after the outside factor $b$. Both are $o(b)$. The correction, counting and cap prices are $O((d+1)m^3L\log b)=o(d b^{2/3})$. In this repair (2) tends to zero, so the same local tests pass. The union over runs still works since $\log(2T)=o(b)$. This proves (5) of the switch proof on both periods.

For the search for a usable switch, change the candidate length to
$$
               q=\lceil\sqrt b/m\rceil,\qquad r=\lceil b^{1/4}\rceil .
$$
This does not change the preceding repair. The guard and global average estimates of §5 of the switch proof apply with at least $cT/q$ disjoint candidates at mutual distance at least $q$, for $q\gg\ell$. In particular with probability $1-O(1/\log b)$ at least half have exterior guards with no more than
$$
                    u^2=m^3(1+\log b)^3/b                            \tag{3}
$$
total squared curvature on the two rings combined. The guard test includes the exterior spatial endpoints. It depends only on the exterior of the full family of candidates. The test used to **select** a switch remains only that both rings lie within chord $b^{-9}$ of identity at each link of the central strip of radius $2\ell$. We prove the uniform conditional success bound
$$
                                p\ge e^{-C m^2\sqrt b}                \tag{4}
$$
on a qualified candidate, given even all other candidate interiors.

## 3. A path between two fixed spatial slices

Write the times of one interval as $0,\ldots,q$. The endpoint spatial links are fixed. Use time links to change gauges when convenient. The following construction specifies a sequence of spatial links $Q_j$ and temporal links $R_j$ between them. Start at either end in the ordered-path gauge of the switch proof. In one step move to the spatial field with the original three windings $w_i$ on the three respective seams and identity elsewhere. The ordered-path sorting error is at most $C m^2 u$ per link. Thus this first step costs at most $C b m^7 u^2$ in kinetic price. Write $w_i=(a_i,v_i)$ as a unit quaternion. We have $|v_i\times v_j|\le C m^2 u$.

If $\max |v_i|\le m\sqrt u$, replace the three imaginary parts by $(1-\tau)v_i$ and normalize each quaternion. Otherwise let $e$ be the unit vector of a largest one, write $v_i=x_i e+y_i$ with $y_i\perp e$, and replace $v_i$ by $x_i e+(1-\tau)y_i$, again normalizing each quaternion. Here $0\le\tau\le1$. In the second case $|y_i|\le C m\sqrt u$ for every $i$. The normalization denominators are bounded below by $1/2$ in both cases. The paths therefore have speed $C m\sqrt u$ or less. Throughout the motion all cross products are bounded by $C m^2 u$. In the second case the cross product before normalization has orthogonal components
$$
            (1-\tau)e\times(x_i y_j-x_j y_i),\qquad
            (1-\tau)^2 y_i\times y_j ,
$$
both bounded by the original cross-product norm. At the end the triple commutes.

Use $r$ equal steps of this path on the seams. Only plaquettes where two seams meet have nonzero spatial cost and there are at most $3m$ of them per time. At most $3m^2$ time plaquettes change per step. The sum of both prices, including spatial plaquettes of the original seam field, is at most
$$
                   C b\,(r m^5 u^2 + m^4u/r).                       \tag{5}
$$

Next choose a common unit axis $e$ and angles $\theta_i\in[-\pi,\pi]$ for the commuting triple. The seam field is gauge equivalent to the constant links $\exp(e\theta_i/m)$ on the entire spatial cube. For example the based gauge with exponent $-e\sum_i x_i\theta_i/m$ at coordinates $0\le x_i<m$ converts a seam field to these links under $U_{x,i}\mapsto g_x U_{x,i}g_{x+i}^{-1}$. Use one time step realizing that change of gauge exactly. With identity temporal links in the resulting frame, decrease all angles linearly to zero over $\lfloor q/5\rfloor$ steps. Every spatial slice is flat, and the total temporal cost is at most $C b m/q$. Use the reverse construction at the far endpoint. Since $r=o(q)$ there is a central identity section of length at least $q/3$. All spatial fibers and all time links there are exactly identity.

The total price $b\sum e_p^2$ of the template, including endpoint spatial faces, is consequently bounded by
$$
    C b\,(m^7u^2+r m^5u^2+m^4u/r+m/q+u^2)\le C' m^2\sqrt b.           \tag{6}
$$
Indeed the first three terms after multiplication by $b$ are bounded by a constant times $(m^{10}+b^{1/4}m^8+b^{1/4}m^{11/2})(1+\log b)^3$, all $o(m^2\sqrt b)$ for $m\le b^{1/32}$. The largest single amplitude tends to zero. Template choices can use fixed tie-breaking and measurable angle conventions.

## 4. Comparing the two conditional integrals

Do this first on one ring. Include with the changed interval a collar of $\ell$ anchor times at both ends. For a fixed exterior, action changes farther out have uniform bound $C b m^3 e^{-a'\ell}=o(1)$ by the time-local estimate. If necessary compare all such exterior sums to their value at one admissible completion. The correction sum inside the enlarged interval is bounded in absolute value by $C m^3(q+\ell)$. We now estimate the integrals of the remaining leading weight with the given exterior.

For an upper bound on the original conditional normalizing integral, the price on the enlarged interval is at least $c b$ times the sum of squared **temporal** face amplitudes based at times $0,\ldots,q-2$. This follows from the local lower bound (2) of the switch proof, since the enlargement contains the required fixed collar. There are
$$
                             N=3m^3(q-1)
$$
interior spatial links. Fix every temporal link. Given the spatial field at $j$, each temporal face based at $j$ is the distance of a single spatial link at $j+1$ from a fixed group element, up to left and right unitaries and inversion. Drop the restrictions after bounding the integrand by these Gaussians. Integrate in descending order from slice $q-1$ through slice $1$. Each link gives
$$
             \int e^{-c b|U-1|^2}dU\le C b^{-3/2}
$$
by the radial Haar formula. The time links then cost one. Thus the upper bound, apart from exterior and correction factors, is $(C b^{-3/2})^N$.

For a lower bound on the successful part, allow a free site gauge $g_j(x)$ on every interior spatial slice, with $g_0=g_q=1$. Set the time links for $0\le j\le q-2$ exactly equal to
$$
                      g_j(x) R_j(x) g_{j+1}(x)^{-1}.
$$
This is a bijective Haar parametrization by all the interior gauges. One solves successively for the next gauge and uses Haar invariance under inversion and translations. It imposes no zero-measure condition. On the central strip and one following slice restrict all the gauges to a ball of chord $b^{-10}$ at identity. Put the last temporal links in caps of radius $b^{-1/2}$ about $g_{q-1}(x)R_{q-1}(x)$. Put the $N$ interior spatial links in caps about
$g_j(x)Q_{j,i}(x)g_j(x+i)^{-1}$ of radius $b^{-1/2}$ except on the central strip where the radius is $b^{-10}$. This is a subset of success for large $b$. Its Haar measure is at least
$$
                (c b^{-3/2})^N
                   \exp[-C m^3(1+\ell)\log b].                       \tag{7}
$$
The bounds use the volume of each three-dimensional cap. A spatially varying gauge costs no curvature, and the perturbations of each face from its gauged template have chord at most $4 b^{-1/2}$. They increase the squared sum to at most twice the template sum plus $C m^3 q/b$. The regular cutoff therefore still holds. At anchors of the enlarged interval use the leading upper bound of the switch proof, (3) for the exterior and the tails beyond the guards. Together the price is at most
$$
              C(m^2\sqrt b + m^3 q + b u^2+b m^3 e^{-a'\ell})
                        \le C' m^2\sqrt b .
$$
The same order pays the correction, since $m^3(q+\ell)=O(m^2\sqrt b)$. In division by the upper integral all $N$ factors $b^{-3/2}$ cancel exactly. The constants to power $N$ and the last factor of (7) cost $O(m^2\sqrt b)$ in log. This proves (4) on the two rings by multiplication and adjustment of $C$. The bound requires no independence between consecutive time intervals.

## 5. Closing the estimate

Choose $C_*$ strictly larger than the constant in (4). The probability of no usable switch on two independent regular rings is at most
$$
                O(1/\log b)+(1-p)^{\lfloor cT/q\rfloor}=o(1)
$$
by repeated conditioning, since each qualified interval has the uniform bound even given the other interiors. Apply the first-success exchange from §6 of the switch proof. At fixed $m$ one detail changes. For the spatial winding term at anchors within $\ell$ of the seams, comparing by its absolute bound alone would cost $C m^3\ell e^{-a m}$. Instead clamp each cylinder to radius $\lfloor\ell/2\rfloor$ at that base and compare to identity. The cylinder tail (9) there and the strong first derivative bound give a cost at most
$$
                        C m^3\ell(e^{-a'\ell}+b^{-9})
$$
summed over both strips. Clamped spatial links beyond each endpoint are copies within the strip. Short arcs of the links to identity hence stay in the common domain. The identity values are identical on both sides, including constants in the $h$ densities. All other switch costs of §6 there still tend to zero, by the choice of $\ell$. This proves its (10). The original Wilson transfer gives (1) by its (11), since $m^3 T(e^{-cb}+e^{-cT})$ tends to zero as well.

The [Lean comparison](UnifiedTheory/Audit/WilsonMarkedFlow.lean) proves preservation of product measure for any switching rule based on the symmetric slice flags, the integral implication given pointwise bounds, the scalar gap implication and some of the earlier positive-weight identities. The [finite replay](data/wilson_sym27_switch.json) enumerates a two-valued range-two control and tests the earlier seam bridge on actual quaternions. Neither checks all hypotheses of this result. The lower bound is on selected spatial boxes. Obtaining small trace at a clock comparable to or shorter than the spatial side, and matching the physical scale in the continuum problem, remain separate questions.

