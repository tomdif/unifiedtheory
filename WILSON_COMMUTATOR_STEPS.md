# A small group commutator paid for by two-link changes

29 December 2026 · Finite Wilson inequalities for review · [Common projections](WILSON_COMMON_LINK_PROJECTIONS.md) · [Application](WILSON_LINK_ROW_COERCIVITY.md)

## 1. Directional steps with a common density

Use the $SU(2)$ Wilson density $p$ with log weight $\beta$ times the sum of real parts of the plaquette quaternions, $\beta\ge0$. Write $dU$ for product probability Haar and $V=\log p$. Take
$$
                          t=\frac{1}{16\sqrt{1+\beta}} .
$$
Rotate a link $i$ by left multiplication by $g$ in an orientation of choice, thus right multiplication by $g^{-1}$ if recorded backwards. Write $L_i^g$ for the map on fields and $\partial_i^g h=h\circ L_i^g-h$ for the difference. Use geodesic lengths on the unit three-sphere. For a set $I$ of up to four links, choose one rotation of length at most $t$ per link, and for each $A\subset I$ let $U_A$ be the field with just those rotations applied. Put
$$
     M_I^2(h)=\sup\int \min_{A\subset I}p(U_A)
                \left|\prod_{i\in I}\partial_i^{g_i} h(U)\right|^2 dU .       \tag{1}
$$
The supremum is over fixed rotations and orientations, outside the integral. All constants below are absolute. From the definition of [the projection $J_I$](WILSON_COMMON_LINK_PROJECTIONS.md#1-a-local-quantity-with-no-cutoff-parameter),
$$
                         M_I(h)\le 2^{|I|}\|J_I h\|.                         \tag{2}
$$
Indeed the alternating sum kills functions missing any one of these links, and hence by continuity the closed span of those subspaces, equal to the orthogonal complement of the common range. The norm bound follows by summing the $2^{|I|}$ translated norms with common density bounded by each translated density. The same statements hold for vector-valued readings.

At the starting point $x$ of the chosen orientation of $i$ let $\mathcal S_x$ be its eight incident links. Suppose $h$ is gauge invariant, $i\in I$, and $I\cap\mathcal S_x=\{i\}$. Then for $1\le|I|\le3$,
$$
          \boxed{\displaystyle
              M_I(h)^2\le C t^{-2}
                      \sum_{j\in\mathcal S_x\setminus\{i\}} M_{I\cup\{j\}}(h)^2.}       \tag{3}
$$
We first prove this with the step at $i$ directed outward from $x$. Section 4 permits changing that orientation.

## 2. One short commutator

First take the rotation $k$ at $i$ of length at most $t^2$, in outward coordinates. We exhibit a list of at most four pairs $a,b$, independent of the field, with
$$
          k=ba(ab)^{-1},\qquad |\log a|,|\log b|\le t .
$$
For every linear functional $s$ on imaginary quaternions one pair on the list satisfies
$$
              s(\log a),\ s(\log b)\le C t^2\|s\| .                 \tag{4}
$$
For nontrivial $k$, write $n$ for its axis. Choose perpendicular unit vectors $u,v$ with $v\times u=n$. Use the four quarter turns of this frame about $n$. Start with $a=\exp(\alpha u)$ and $b=\exp(\alpha v)$ where $\sin^2\alpha=\sin(|\log k|/2)$, so $\alpha\le t$. Then $ba-ab=2\sin^2\alpha\, n$. The chord of the commutator from one therefore gives exactly the required angle, with axis within $C\alpha$ of $n$ by multiplication by $(ab)^{-1}$. Conjugate the pair by a common rotation correcting this axis, moving the frame by $O(\alpha)$. One of the four uncorrected frames has both scalar products with $s$ nonpositive. After correction it gives (4). Identity needs no argument.

Write $F=\prod_{m\in I\setminus\{i\}}\partial_m^{g_m}h$. It is unchanged by simultaneous gauge rotation at $x$, since the other rotations miss $x$. Let $L_*^g$ denote simultaneous outward rotation on the seven other incident links. At a field $X$ one has exactly
$$
 \begin{aligned}
   F(L_i^{ba}X)-F(L_i^{ab}X)
      &=\partial_i^a(F\circ L_*^{b^{-1}}-F)(X)
        -\partial_i^b(F\circ L_*^{a^{-1}}-F)(X).
 \end{aligned}                                                       \tag{5}
$$
This follows by rotating the entire star in the two double terms. The remaining single changes cancel by the same invariance. With $X=L_i^{(ab)^{-1}}U$ the left side is the required difference.

## 3. Controlling every corner, including the intermediate ones

At $U$ let $s_j$ be the derivative of $V$ for rotation at link $j$ in its outward frame. Then $\sum_{\mathcal S_x}s_j=0$ and $\|s_j\|\le6\beta$. For any fixed bounded number of link rotations of lengths $O(t)$, the log density change equals the sum of their first variations at $U$ with error at most $C\beta t^2\le C$. This follows by twice differentiating the finitely many affected plaquette products, and also holds for compositions at a link. At fields differing by the other rotations in (1) the same first variations can still be used for the star changes, with the same order of error.

Choose the pair in (4) for $s=s_i$ and call the two linear values $A,B$. Both are bounded above by a constant. Telescope $L_*^{b^{-1}}$ in the first term of (5) one link at a time, in decreasing order of the seven first variations. Their sum is $B$, so every partial sum is at least $\min(0,B)$. Including the move from $U$ to $X$ and the optional $a$ move, the star contribution is at least
$$
                     -A-B+\min(0,A)+\min(0,B)\ge-C .
$$
Exchange $A,B$ for the second term. Thus all the corners in every telescoped difference have density at least a fixed multiple of the minimum of the initial densities at the other changed links. The order may depend on the field. There are only finitely many choices of orders and pairs. Bound the integral on each such piece by the integral on the full space after the fixed change of variables to the base of the relevant rectangle. This preserves Haar and the common density is controlled as just proved. Squaring (5) gives (3) **without** the factor $t^{-2}$ for this shorter step in the outward orientation.

For an outward rotation of length up to $t$, use at most $\lceil1/t\rceil$ equal substeps of length at most $t^2$. Every intermediate log density is at least the smaller endpoint log density minus $C\beta t^2$ by the second derivative bound along this arc, separately for every subset of other changes. Cauchy–Schwarz and translation of bases cost at most $C/t^2$ in the squared inequality. This proves the fixed outward version.

## 4. Changing ends of an edge

For a fixed rotation in the other orientation take the two link values $u,u'$ in outward coordinates. They are at distance at most $t$. Insert an intermediate $z$ within distance $t/4$ of their geodesic midpoint. Use the half of that ball on which the linear variation of $V$ at the midpoint toward $z$ is nonnegative, with the other links at their initial values. This set has Haar mass at least $ct^3$. Its points are within distance $t$ of both endpoints. At every subset of the other changes the density at $z$ is at least a constant times the smaller endpoint density. Indeed the midpoint has this property by the arc estimate, and changing the other links perturbs the first variation over the inserted step by $O(\beta t^2)$.

Bound the squared difference of $F$ by twice the sum of squares through $z$, average with normalized Haar on that half-ball, and use the preceding comparison of minima. The first term is at most a constant times the outward squared supremum, by extending to the full ball around $u$, changing $z$ to $g u$ and integrating fixed $g$ against Haar with the factor $C/t^3$. For the other term change the base to $u'$ by the original fixed rotation, preserving Haar, and repeat. This proves (3) with the stated orientation freedom. The argument avoids replacing a fixed rotation by a field-dependent rotation under a supremum outside the integral.

## 5. A single tilted coordinate

Write $r_i=\beta|\Sigma_i|$ for the tilt at $i$ where $\Sigma_i$ is the sum of its six unit staples. A second estimate is
$$
 \boxed{\displaystyle
   \mathbb E\left[\frac{1+r_i}{1+\beta}\,|Q_i h|^2\right]
                                          \le C M_{\{i\}}^2(h).}   \tag{6}
$$
To prove it condition on all other coordinates. The remaining density on $S^3$ is proportional to $\exp V_i(u)$ with $V_i$ linear in $u$ in the ambient four-space, $|\nabla^2 V_i|\le r_i\le6\beta$. Put $s=\nabla V_i(u)$ in the tangent space and use the center
$$
              z(u)=\exp_u\left(\frac{t}{2}
                             \frac{s}{\sqrt{t^{-2}+|s|^2}}\right).
$$
The derivative of this map is bounded by $C(1+t^2 r_i)\le C$. Smooth the reading by a nonnegative normalized radial bump of radius $t/8$ around $z(u)$ relative to Haar. For example use a fixed smooth nonzero radial bump in the tangent unit ball and the scaled exponential coordinates. Its density $K(u,y)$ is at most $Ct^{-3}$ and its derivative in $u$ at fixed $y$ at most $Ct^{-4}$. The normalizing factor is independent of the center. Every point on this support has $V_i(y)\ge V_i(u)-C$. For $|s|\le1/t$ this follows directly. Otherwise along the center arc the gain is at least $t|s|/(2\sqrt2)-C r_i t^2$, and the short final arc costs at most $t|s|/8+C r_i t^2$.

For $f$ the conditional reading and $f_0(u)=\int K(u,y) f(y)\,dy$, subtraction of $f(u)$ inside the derivative and Cauchy–Schwarz show
$$
 |f-f_0|^2+t^2|\nabla f_0|^2
           \le C t^{-3}\int_{\operatorname{dist}(u,y)\le t,\ V_i(y)\ge V_i(u)-C}
                                      |f(y)-f(u)|^2\,dy.
$$
The bound uses the union of the supports of the kernel and its derivative. The tilted-sphere diffusion gap is at least $\max(3,r_i+1/2)$ by [the one-link calculation](WILSON_LINK_RESOLVENT_COMPARISON.md#2-sharp-tilted-spin-estimate). Apply it to $f_0$ and use the first term for the smoothing error. Since $t^{-2}=256(1+\beta)$ this bounds the conditional variance multiplied by $(1+r_i)/(1+\beta)$ by the integrated right side up to a constant. On its domain the density at $u$ is at most a constant times the common minimum. Put $y=gu$ and integrate the other links **before** taking a supremum over fixed $g$. The small Haar ball has mass at most $C t^3$. This proves (6), first for smooth readings and then by density and (2).

The score ordering in §3 and the uphill part of the smoothing in §5 are needed for the scale $t\asymp(1+\beta)^{-1/2}$. A uniform comparison between the original weight and every shifted weight on a ball of this size would lose an exponential in $\sqrt\beta$.

[Checks](scripts/wilson_link_row_checks.py) · [Data](data/wilson_link_row_checks.json) · [Lean](UnifiedTheory/Audit/WilsonLinkRowBounds.lean)

